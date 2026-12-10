#!/usr/bin/env python3
"""Check a named Rocq VC with Z3 and reconstruct its proof against the original formula."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
COLUMN = re.compile(r"\b(?:[lr][0-9]+|out[LR])\b")
PRELUDE = """(define-fun signedCode ((n Int)) Int (ite (> n 0) (- (* 2 n) 1) (- (* 2 n))))
(define-fun-rec headCode ((n Int)) Int
  (ite (<= n 0) 0 (ite (= (mod n 2) 1) 0 (+ 1 (headCode (div n 2))))))
(define-fun-rec tailCode ((n Int)) Int
  (ite (<= n 0) 0 (ite (= (mod n 2) 1) (div n 2) (tailCode (div n 2)))))
"""


def qualid(text):
    if not IDENTIFIER.fullmatch(text):
        raise argparse.ArgumentTypeError("expected a qualified Rocq identifier")
    return text


def rocq_command():
    flags = []
    for line in (ROOT / "_CoqProject").read_text().splitlines():
        words = line.split()
        if words[:1] == ["-R"]:
            flags.extend(["-R", str(ROOT / words[1]), words[2]])
    return ["rocq", "compile", *flags]


def check(args, work):
    calls = 0

    def unknown(reason, detail=""):
        return {"status": "Unknown", "reason": reason, "detail": detail, "solver_calls": calls}

    imports = ("From Stdlib Require Import Strings.String.\n"
               "From ContextTyping Require Import VCExport.\n"
               f"Require Import {args.module}.\n")
    export = work / "ExportVC.v"
    export.write_text(imports + "Open Scope string_scope.\nSet Printing Width 1000000.\n"
                      + f"Eval vm_compute in (VCExport.render {args.formula}).\n")
    command = rocq_command()
    try:
        report = subprocess.run([*command, str(export)], capture_output=True, text=True,
                                timeout=args.proof_timeout)
    except subprocess.TimeoutExpired:
        return unknown("export_timeout")
    if report.returncode:
        return unknown("formula_export_failed", report.stderr.strip())
    match = re.search(r'^\s*=\s*"([^"]+)"\s*:\s*string\s*$', report.stdout, re.MULTILINE)
    if match is None:
        return unknown("unsupported_export", report.stdout.strip())
    formula = match.group(1)
    declarations = "".join(f"(declare-const {name} Int)\n" for name in sorted(set(COLUMN.findall(formula))))
    query = f"(set-option :timeout {args.timeout_ms})\n{PRELUDE}{declarations}(assert (not {formula}))\n(check-sat)\n"
    if args.smt2:
        args.smt2.write_text(query)
    if args.timeout_ms == 0:
        return unknown("solver_timeout", "zero solver time budget")
    calls += 1
    try:
        solver = subprocess.run(["z3", "-in"], input=query + "(get-info :reason-unknown)\n", capture_output=True, text=True,
                                timeout=args.timeout_ms / 1000 + 2)
    except subprocess.TimeoutExpired:
        return unknown("solver_timeout")
    lines = solver.stdout.strip().splitlines()
    response = lines[0] if lines else ""
    if solver.returncode or response != "unsat":
        if response == "sat":
            return unknown("invalid_vc", "Z3 found a model of the negated obligation")
        if response == "unknown":
            detail = " ".join(lines[1:])
            return unknown("solver_timeout" if "timeout" in detail.lower() else "solver_unknown", detail)
        return unknown("solver_error", (response + "\n" + solver.stderr).strip())

    cert = work / "CheckedVC.v"
    cert.write_text(imports + f"#[export] Instance checked_obligation : QuantifiedVC.Certificate {args.formula}.\n"
                    + "Proof. reconstruct_vc. Qed.\n")
    try:
        proof = subprocess.run([*command, str(cert)], capture_output=True, text=True, timeout=args.proof_timeout)
    except subprocess.TimeoutExpired:
        return unknown("proof_timeout")
    if proof.returncode:
        return unknown("proof_reconstruction_failed", proof.stderr.strip())
    if args.certificate:
        with tempfile.NamedTemporaryFile(dir=args.certificate.parent, delete=False) as dest:
            dest.write(cert.read_bytes())
        os.replace(dest.name, args.certificate)
    return {"status": "Verified", "formula": args.formula, "solver_calls": calls,
            "proof": "Rocq checked", "certificate": str(args.certificate) if args.certificate else None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=qualid)
    parser.add_argument("formula", type=qualid)
    parser.add_argument("--timeout-ms", type=int, default=5000)
    parser.add_argument("--proof-timeout", type=int, default=60, help="Rocq budget in seconds per invocation")
    parser.add_argument("--certificate", type=Path, help="write the reconstructed instance on success")
    parser.add_argument("--smt2", type=Path, help="write the generated solver query")
    args = parser.parse_args()
    if args.timeout_ms < 0 or args.proof_timeout <= 0:
        parser.error("invalid solver or proof budget")
    with tempfile.TemporaryDirectory() as folder:
        try:
            result = check(args, Path(folder))
        except FileNotFoundError as exc:
            result = {"status": "Unknown", "reason": "missing_dependency_or_path", "detail": str(exc)}
        except subprocess.TimeoutExpired:
            result = {"status": "Unknown", "reason": "solver_timeout"}
    print(json.dumps(result))
    return 0 if result["status"] == "Verified" else 1


if __name__ == "__main__":
    raise SystemExit(main())
