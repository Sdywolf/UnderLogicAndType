#!/usr/bin/env python3
"""Re-run the 22 full-target checks in their original annotation scopes using the unified API."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# Each pair names the original completed and total invocations, including
# their annotations. Only the added calls to the unified API are timed.
SUITE = [
    ("H1","ExceptionTraversal","checked","total_result"),
    ("H2","PrivateLength","private_length","total_result"),
    ("H3","PrivilegedReport","worker_checked","total_mode_result"),
    ("H4","DependentCell","conditional_read","total_mode_result"),
    ("H5","MemoTraversal","component_checked","component_total"),
    ("H6","OverwriteFrame","public_overwrite","total_result"),
    ("H7","ReentrantSchedule","open_program_refuted","total_mode_result"),
    ("H8","ServiceEffects","open_service_checked","total_mode_result"),
    ("H9","CallbackSelection","secret_selection","total_selection"),
    ("G1","UnboundedInteger","shift_verified","shifted_total"),
    ("G2","UnboundedInteger","bounded_refuted","bounded_total"),
    ("G3","PublicMinimum","conditional_separation","total_mode_result"),
    ("G4","FlipBit","complete_function_checked","total_mode_result"),
    ("G5","CoinAddition","complete_function_refuted","total_mode_result"),
    ("G6","P4GNI","open_program_checked","total_mode_result"),
    ("G7","MaskedTraversal","masked_checked","total_result"),
    ("N1","HypraInteger","dot_result","total_mode_result"),
    ("N2","CounterInvariant","counter_checked","total_result"),
    ("N3","RedShift","full_observer_refuted","total_mode_result"),
    ("N4","Webstore","direct_check","total_mode_result"),
    ("N5","ReviewerNotifications","public_sort_checked","total_public"),
    ("N6","ReviewerNotifications","private_sort_refuted","total_private"),
]
# Extra targets on existing programs. Keep the original 22 comparisons
# stable, and expose the two independent obligations for explicit runs.
ADDITIONAL = [
    ("H5_invariant","MemoTraversal","cache_checked","total_result"),
    ("G4_precise","FlipBit","precise_checked","precise_total"),
]
TIMING = re.compile(r"^Chars (\d+) - (\d+) .*? ([\d.]+) secs", re.MULTILINE)


def measure(job):
    case, module, completed, total = job
    original = (ROOT / f"ContextTyping/examples/{module}.v").read_text()
    targets = {}
    for mode, name in [("completed", completed), ("total", total)]:
        pattern = (r"\bExample\s+" + name + r"\s*:\s*check_security_type\s+([^=]+?)"
                   + r"\s*=\s*(Verified|Refuted|Unknown)\.\s*Proof\..*?Qed\.")
        match = re.search(pattern, original, re.DOTALL)
        if not match:
            raise ValueError(f"missing full-target invocation {module}.{name}")
        args, status = match.groups()
        targets[mode] = {"args": " ".join(args.split()), "status": status,
                         "theorem": f"{module}.{name}", "offset": match.end()}
    text = "From ContextTyping Require Import SecurityChecker.\n"
    last = 0
    for mode, target in sorted(targets.items(), key=lambda item: item[1]["offset"]):
        pos = target.pop("offset")
        text += original[last:pos] + "\n"
        last = pos
        start = len(text.encode())
        text += f"Example measured_{mode} : SecurityChecker.verdict {target['args']} = {target['status']}.\n"
        middle = len(text.encode())
        text += "Proof. reflexivity. Qed.\n"
        target["span"] = (start, middle, len(text.encode()))
        if target["status"] == "Unknown":
            # Inspect the API result while local probes are still in scope.
            # Delimit the reason because Rocq can wrap its arguments across lines.
            text += (f"Goal True. Proof. let r := eval vm_compute in "
                     f"(SecurityChecker.check_context_type {target['args']}) in\n"
                     "  lazymatch r with SecurityChecker.UnknownBecause ?why =>\n"
                     f'    idtac "DIAGNOSTIC_{mode}" why "END_DIAGNOSTIC" end.\n'
                     "  exact I. Qed.\n")
        elif mode == "completed":
            accessor = {"Verified": "sound", "Refuted": "refutation"}[target["status"]]
            text += (f"Definition checked_evidence := check_security_type_{accessor} {target['args']} (eq_trans (eq_sym (SecurityChecker.status_agrees {target['args']})) measured_completed).\n"
                     "Print Assumptions checked_evidence.\n")
    # Restore the enclosing sections/modules without replaying unrelated
    # proofs following the last measured assertion.
    stack = []
    for kind, name in re.findall(r"^(Module|Section|End)\s+(\w+)\.", original[:last], re.MULTILINE):
        if kind == "End":
            if stack.pop() != name:
                raise ValueError(f"unbalanced section around {module}.{name}")
        else:
            stack.append(name)
    text += "".join(f"End {name}.\n" for name in reversed(stack))
    flags = []
    for line in (ROOT / "_CoqProject").read_text().splitlines():
        parts = line.split()
        if parts[:1] == ["-R"]:
            flags.extend(["-R", str(ROOT / parts[1]), parts[2]])
    with tempfile.TemporaryDirectory() as folder:
        test = Path(folder) / f"Measure{case}.v"
        test.write_text(text)
        run = subprocess.run(["rocq", "compile", "-time", *flags, str(test)], text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError(f"{case} failed\n{run.stderr}\n{run.stdout[-700:]}")
    timings = [(int(a), int(b), float(t)) for a,b,t in TIMING.findall(run.stdout)]
    for mode, target in targets.items():
        start, middle, end = target.pop("span")
        stages = [t for a,b,t in timings if start <= a < middle]
        proof = [t for a,b,t in timings if middle <= a < end]
        if len(stages) != 1 or len(proof) != 3:
            raise ValueError(f"missing timing for {case}: {stages}, {proof}")
        target["elaboration_s"] = stages[0]
        target["proof_s"] = round(sum(proof), 3)
        if target["status"] == "Unknown":
            reason = re.search(rf"DIAGNOSTIC_{mode}\s+(.+?)\s+END_DIAGNOSTIC", run.stdout, re.DOTALL)
            if not reason:
                raise ValueError(f"missing diagnostic for {case} ({mode})")
            target["diagnostic"] = " ".join(reason.group(1).split())
    # null means there was no completed evidence to audit. An empty list
    # means Rocq audited a proof closed under the global context.
    assumptions = None
    if targets["completed"]["status"] != "Unknown":
        assumptions = sorted(set(re.findall(r"^(\w+(?:\.\w+)+)\s*:", run.stdout, re.MULTILINE)))
        if not assumptions and "Closed under the global context" not in run.stdout:
            raise ValueError(f"missing assumptions audit for {case}")
    return {"benchmark": case, "module": module, **targets, "assumptions": assumptions}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--output", type=Path)
    parser.add_argument("cases", nargs="*")
    args = parser.parse_args()
    suite = SUITE + ADDITIONAL if args.cases else SUITE
    known = {job[0] for job in suite}
    if args.jobs < 1 or not set(args.cases) <= known:
        parser.error("use a positive job count and benchmark IDs from the suite")
    jobs = [job for job in suite if not args.cases or job[0] in args.cases]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(measure, jobs))
    data = json.dumps(results, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
