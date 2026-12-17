# Evaluation of the open-program security checker

In completed-execution mode, the unified checker verified 17 positive targets and refuted 5 negative targets. All 22 expected outcomes were obtained. Seven positive higher-order results assume the source callback contracts stated below. H2 also uses contracts in checking, and proves them for its concrete implementation. In total mode four checks returned Refuted and eighteen returned Unknown. A completed counterexample invalidates the security component even in total mode. The total-mode Unknown for N3 records a missing total-mode checker rule, despite the independently established completed counterexample.

## Programs, complete targets and timings

Each program and context name is local to its linked module. The context is the first entry in each program cell. The final argument is that module’s `target`. In the target column O denotes `CTOver TNat qual_top`, P denotes `CTPersist O`, D{X} T denotes `CTDot X T`, and S{X} T denotes `CTResultSep X T`. Entries in braces are free columns. F is the entire type `CTArrow O (CTWand O (CTResultSep {[LVBound 1]} O))`. Its key refers to the outer argument. All codes for signed numbers, pairs, lists, or observations are ordinary CoreLang naturals or explicitly typed readers as defined in the linked sources.

Times are seconds from one Rocq 9.1.1 run with two measurement workers. Each cell reports the verdict followed by statement elaboration / proof checking and closure. The timer prints milliseconds, so 0.000 is below the displayed precision. Each timed theorem makes a fresh unified API call in the original scope of the annotations. Compilation of the surrounding file, semantic correspondence proofs, and manual proof development are excluded. Loaded dependencies and elaboration caches can affect timings.

| Case and source | Context and symbolic program | Target | Completed, seconds | Total, seconds |
| --- | --- | --- | --- | --- |
| [H1 · iter](../ContextTyping/examples/ExceptionTraversal.v) | `annotated program` | D{8,10} P | Verified 0.001 / 0.017 | Unknown 0.000 / 0.000 |
| [H2 · length′](../ContextTyping/examples/PrivateLength.v) | `annotated program` | D{3} P | Verified 0.000 / 0.002 | Unknown 0.000 / 0.000 |
| [H3 · addPrivileged](../ContextTyping/examples/PrivilegedReport.v) | `annotated program` | D{public_args} P | Verified 0.000 / 0.005 | Unknown 0.000 / 0.000 |
| [H4 · valDep](../ContextTyping/examples/DependentCell.v) | `annotated program` | D∅ P | Verified 0.000 / 0.002 | Unknown 0.000 / 0.000 |
| [H5 · memoize](../ContextTyping/examples/MemoTraversal.v) | `annotated program` | D{12} P | Verified 0.001 / 0.157 | Unknown 0.000 / 0.000 |
| [H6 · awk](../ContextTyping/examples/OverwriteFrame.v) | `annotated program` | D∅ P | Verified 0.000 / 0.001 | Unknown 0.000 / 0.000 |
| [H7 · awk_bad](../ContextTyping/examples/ReentrantSchedule.v) | `environment program` | S{secret} O | Refuted 0.002 / 0.010 | Refuted 0.007 / 0.059 |
| [H8 · lambda_service](../ContextTyping/examples/ServiceEffects.v) | `annotated H8StatePassing.body` | D{public_key} P | Verified 0.000 / 0.004 | Unknown 0.000 / 0.000 |
| [H9 · leak_funs](../ContextTyping/examples/CallbackSelection.v) | `annotated program` | D{5} P | Verified 0.000 / 0.003 | Unknown 0.000 / 0.000 |
| [G1 · C3](../ContextTyping/examples/UnboundedInteger.v) | `environment (choice_term shift)` | S{high} O | Verified 0.059 / 0.006 | Unknown 0.064 / 0.000 |
| [G2 · C4](../ContextTyping/examples/UnboundedInteger.v) | `environment (choice_term bounded)` | S{high} O | Refuted 0.172 / 0.052 | Refuted 0.240 / 0.104 |
| [G3 · ForEx](../ContextTyping/examples/PublicMinimum.v) | `environment program` | D{low} S{high} O | Verified 0.279 / 0.066 | Unknown 0.002 / 0.000 |
| [G4 · nondet-nonleak2](../ContextTyping/examples/FlipBit.v) | `CtxEmpty program` | F | Verified 0.006 / 0.084 | Unknown 0.020 / 0.000 |
| [G5 · nondet-leak2](../ContextTyping/examples/CoinAddition.v) | `CtxEmpty program` | F | Refuted 0.005 / 0.074 | Refuted 0.013 / 0.013 |
| [G6 · p4_gni](../ContextTyping/examples/P4GNI.v) | `environment program` | S{secret} O | Verified 0.001 / 0.001 | Unknown 0.006 / 0.000 |
| [G7 · HSL masked list](../ContextTyping/examples/MaskedTraversal.v) | `environment program` | D{count} S{high} O | Verified 0.036 / 0.048 | Unknown 0.006 / 0.000 |
| [N1 · Hypra secure](../ContextTyping/examples/HypraInteger.v) | `environment program` | D{low} P | Verified 0.060 / 0.010 | Unknown 0.017 / 0.000 |
| [N2 · RedSoundRSE (secure)](../ContextTyping/examples/CounterInvariant.v) | `environment program` | D{field} P | Verified 0.061 / 0.009 | Unknown 0.006 / 0.000 |
| [N3 · RedSoundRSE (leaking)](../ContextTyping/examples/RedShift.v) | `environment program` | D{y0,y1,y2,field} P | Refuted 0.003 / 0.083 | Unknown 0.006 / 0.000 |
| [N4 · Webstore](../ContextTyping/examples/Webstore.v) | `environment program` | D{product_id} P | Verified 0.002 / 0.002 | Unknown 0.054 / 0.000 |
| [N5 · ReviewerAnonymity-NoLeak](../ContextTyping/examples/ReviewerNotifications.v) | `environment safe` | D{pub} P | Verified 0.217 / 0.042 | Unknown 0.187 / 0.000 |
| [N6 · ReviewerAnonymity-Leak](../ContextTyping/examples/ReviewerNotifications.v) | `environment leaking` | D{pub} P | Refuted 0.259 / 0.073 | Refuted 0.315 / 0.151 |

## Additional targets on the same programs

These two checks use the same timing and evidence audit. The counts above cover the original 22 targets. Run `python3 tools/evaluate_security.py --jobs 2 H5_invariant G4_precise` to reproduce the additional results.

| Check | Context, program and target | Completed, seconds | Total, seconds |
| --- | --- | --- | --- |
| `MemoTraversal.cache_checked` | `checked_cache loop_program target` | Verified 0.001 / 0.004 | Unknown 0.000 / 0.000 |
| `FlipBit.precise_checked` | `CtxEmpty program precise_target` | Verified 5.775 / 0.027 | Unknown 5.432 / 0.000 |

H5 checks the seed and an invariant-preserving update. For each initialized entry the saved value equals g(key). The proof instantiates that step with the original update and discharges its contract from the callback graph. G4 uses the unchanged function with a precise Over/Under intersection supported on both arguments. It requires both outputs at each input. Both additional evidence objects use inherited proof irrelevance.

## Unknown results

For either mode the JSON field `diagnostic` records the reason carried by
`SecurityChecker.UnknownBecause`. Diagnostic extraction is outside the timed
verdict. The top-level `assumptions` field audits completed-mode evidence.
It is `null` when that mode gives Unknown and `[]` when an actual proof
is closed under the global context. A total-mode Unknown leaves a completed
audit intact.

Run `python3 -B -m unittest tools.test_evaluate_security` after building.
The repeated-row control `SameInput.invalid_swap` reports
`NoApplicableCompletedRule`. The driver keeps the total-mode result from
`total_private`, whose separate scope contains the original swap probe.
This control is outside the benchmark counts.

## Evidence and annotation burden

Each named assertion checks the original context, term, and target. The script extracts the corresponding derivation or counterexample from the unified verdict and calls `Print Assumptions` on that object. The same module contains the operational correspondence proof. Counterexample annotations are candidates checked by the algorithm. The generic checker imports none of these example modules.

| Case | Evidence in the linked module | Reasoning, annotations and observation boundary |
| --- | --- | --- |
| H1 | `ExceptionTraversal.checked` | Related accumulator, error tag, count, private state and abstract callback. A public field selects the observed component of the final state. |
| H2 | `PrivateLength.private_length` | Public iteration count and accumulator, private element reader. The source increment closure and list reader discharge their contracts for arbitrary equal-length lists. |
| H3 | `PrivilegedReport.worker_checked` | The worker contract preserves the public state projection. The public column packs the report and initial public state. The guard selects the worker arm. |
| H4 | `DependentCell.conditional_read` | An abstract cell callback preserves flag equality and payload equality when the flag permits disclosure. The caller reads the returned cell. |
| H5 | `MemoTraversal.component_checked` | The open client checks equality of the saved answers and ordered history. The separate iterator check above proves the graph invariant. Equality at every public index recovers the complete list. |
| H6 | `OverwriteFrame.public_overwrite` | An abstract callback preserves the singleton cell containing 1. The client overwrites the secret before calling it. |
| H7 | `ReentrantSchedule.open_program_refuted` | Proposed schedules and inputs 2 and 0. Replay reaches the parent read of 0 and excludes it at secret 2 across all possible completions. |
| H8 | `ServiceEffects.open_service_checked` | Two abstract curried callbacks, related intermediate states and a public observer for the returned boolean and final public state. Private state may differ. |
| H9 | `CallbackSelection.secret_selection` | Two independently preserving closures may differ across runs. The client chooses under a private guard and applies the selected closure. |
| G1 | `UnboundedInteger.shift_verified` | The signed draw covers all integers. The local inverse for o is o − h. [Checked derivation](compositional-integer-choices.md) |
| G2 | `UnboundedInteger.bounded_refuted` | Two proposed input/draw pairs at highs 10 and 11. The checked upper bound excludes output 20 at 10, although it is reachable at 11. |
| G3 | `PublicMinimum.conditional_separation` | Both natural-draw branches cover the interval starting at the public minimum. Public equality transfers the bound. [Missing-premise tests](../ContextTyping/examples/ChoiceRangeControls.v) |
| G4 | `FlipBit.complete_function_checked` | Both binders are checked. The two branches offer the same two results in opposite orders, so matching choices can differ. |
| G5 | `CoinAddition.complete_function_refuted` | Both binders are checked. Supplied coin schedules distinguish two secrets at the same public argument. One output has no matching execution. |
| G6 | `P4GNI.open_program_checked` | Structural coverage proves both inclusions for the signed comparison and the two orders of the coin. No annotation. |
| G7 | `MaskedTraversal.masked_checked` | Public length and the proved full-range XOR draw permit a single matching traversal for the entire encoded list. Source correspondence includes allocation and pointer traversal. |
| N1 | `HypraInteger.dot_result` | Symbolic path arithmetic across both conditionals. Also checks low-to-low under a persistent low binding and the dependent Over refinement ν = 2l. |
| N2 | `CounterInvariant.counter_checked` | Supplied lower bound on the third register. The checker discharges initialization and preservation and proves agreement for every public field. |
| N3 | `RedShift.full_observer_refuted` | The generic checker varies a nonpublic column, replays the loop, and distinguishes a final field. Quantifying the field is equivalent to equality of the source tuples. |
| N4 | `Webstore.direct_check` | Symbolic evaluation follows allocation, writes and the final read back to the public product identifier. No address bound or witness annotation. |
| N5 | `ReviewerNotifications.public_sort_checked` | Stable sort uses the public comparator. Projection commutes with sorting and the returned encoding retains the complete ordered list of payloads. |
| N6 | `ReviewerNotifications.private_sort_refuted` | Supplied reviewer-ID swap, identical public records. The private comparator reverses the notification order. Both completed lists are replayed. |

Callbacks are checked modularly for H1–H6, H8 and H9. The annotations include function contracts, observer representation laws, and, for traversal, accumulator invariants. H5 assumes the functional result contract g(q) while leaving the callback’s private state transitions abstract. G2, G5, H7 and N6 supply candidate witness data. N3 synthesizes its inputs. N2 supplies a register bound. The remaining first-order cases use structural or arithmetic rules, or the standard operational lemmas for their combinators. Exact operational correspondence of an encoding is proved separately and is excluded from checker timing.

The 22 completed decisions produced 22 kernel-checkable evidence objects with zero external solver invocations. All use inherited proof irrelevance. G4, G6, N4 and the five negative certificates additionally use inherited dependent functional extensionality and propositional extensionality. The general native total-correctness theorem also uses classical excluded middle and constructive indefinite description. These logical dependencies are distinct from callback contracts, which are premises quantified in the annotated result. The Python driver, its timings, and Z3 do not add proof constants.

The separate quantified-VC integration tests made three solver invocations. Two returned unsat, of which one reconstructed in Rocq. The other needed a witness outside the reconstruction fragment. One returned sat, and the zero-budget test stopped before invocation. Only the reconstructed VC gave a positive certificate. Neither a satisfying assignment to a negated VC nor a timeout is reported as a program refutation.

## Reproduction

Build the project with the toolchain and commands in the [checker guide](security-checker.md). Run `python3 tools/evaluate_security.py --jobs 2 --output /tmp/security-results.json` in that toolchain at the repository root. Supplying case IDs restricts the run, for example `python3 tools/evaluate_security.py G4 H5 N6`. The JSON contains both exact API argument lists, statuses, timing components, evidence names and per-case axiom audits. [Measurement driver](../tools/evaluate_security.py)
