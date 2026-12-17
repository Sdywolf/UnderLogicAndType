# Checking NI and GNI on open CoreLang terms

The [checker guide](security-checker.md) describes the delivered interface and proof rules. The [evaluation](security-checker-evaluation.md) records the final dual-mode measurements. The sections below also retain earlier milestone timings.

## Baseline

The starting revision of `noninterference` is
`f110a451e8fe1518ae75eb2c5892279019a39feb`. `Syntax.context_ty` has
Over, Under, intersection, union, sum, arrow, separating arrow and
persistence. `Typing.sub_type_under` is semantic entailment at equal
erasure. `Soundness.Fundamental` is parameterized by a well-formed
primitive context. Its totality guard is part of the meaning of every
existing type. `ProgramInference.bidirectional` already handles open
applications with closed function contracts. Its boolean failure has no
semantic negation theorem. `ContextSynthesis.checked_numeric` recognizes
a closed numeric fragment. Neither procedure establishes the general
open-program relational judgment.

The benchmark definition `ObservationTyping.GNI` quantifies over two
completed observations. The operational relation for new checks is
`tm_eval_in_store σ e v`, on the original CoreLang term. In particular,
`SynthesisObservations` and the `residual` benchmark encodings do not
supply the input to verification. The Python prototype uses symbolic
integer terms and path conditions. Its SMT answers have no Rocq proof.

## Declarative design

Write R(i,v) for admissibility of input i and a completed evaluation to
public observation v. For a public input condition l, restrict R to that
fiber *before* projecting the secret key X. Let F(a,v) mean that some
input in this restriction has key a and returns v. The full input key
domain D consists of the projections of all admissible inputs. The
completed domain C(a) is ∃v. F(a,v). Write O(v) = ∃a. F(a,v).

| Judgment | Required coverage |
| --- | --- |
| Total result separation | Must-termination on each admissible input, inner type, and F(a,v) iff D(a) ∧ O(v) |
| Termination-insensitive result separation | Inner completed-observation constraint and F(a,v) iff C(a) ∧ O(v) |
| NI in a public fiber | Any two completed observations in the fiber are equal |

The two products coincide when every admissible input has a completed
execution. Existence of a completion alone does not imply must-termination.
For an empty relation the completed product holds, but supplies neither an
inhabited capability nor an Under proof. A singleton collection of
capabilities also requires at least one completed key. Multiple observations
inside that common capability are allowed. Key-based exchange coincides
with exchange at a specified entire input when the key and public fiber
identify that input. Otherwise it only gives a matching input in the same key
class.

For native types the implemented clauses follow
`ni-gni-context-types.tex` and `result-separation-gni.tex`. Both constructors
preserve erasure and add X to the support at the depth of the surrounding
type. Open and shift X at that depth, and recurse into the body at the
same depth. The result binder belongs to the refinement inside the body.
Closing a free index by a closed store removes that constant observation.
Well-formedness requires X in scope and the inner type well formed.
Dot interprets the *entire* inner judgment in each nonempty X-fiber.
Separation conjoins the inner judgment with the applicable product above.
Use `FFibVars` for Dot, and `tm_fiber_result_on` for a projected evaluation.
The results must commute with environment restriction, opening, term
equivalence and dependent arrow instantiation before transporting the
existing fundamental theorem to the extended grammar.

## Algorithm and obligations

Synthesis returns an intermediate type and evidence. Checking first uses
the directed rule for a known arrow, persistence, Dot or separation target.
The general rule synthesizes and applies a proved subtype. For a dependent
application, check the argument and open the codomain with its bound
name. A separating application also needs a witness for the context
product. Structural subtyping has recursive obligations, including
contravariant domains, covariant instantiated codomains and a proof of
refinement implication. A semantic Rocq qualifier outside the reified
fragment leaves an outstanding implication.

For each branch keep the guard and symbolic result in scope across lets.
NI compares path pairs with independent choices. GNI requires a match in
the first fiber for an observation of the second. One sufficient rule uses
a shared upper bound on all reachable results and a lower bound covering
that bound at *each* active key. A second rule validates a proposed witness
against the transition relation. A quantified entailment may discharge
either obligation if its proof reconstructs in Rocq. Refutation requires
executions and, for GNI, evidence of nonreachability in the matching fiber.

A higher-order state/effect contract relates two initial states and
arguments to two final states and returns. Application consumes the
relational argument premise. Sequential composition transports the
postcondition as the precondition of the second call. H8 requires equal
public projections after the first callback and equality of the boolean
observation and public projections after the second. Function identity and
captured state must survive the let; generating a fresh closure per call
changes the joint observation. A recursive implementation additionally
needs initialization, preservation across recursive calls, and exit.
Total mode adds a well-founded decrease. Under claims in either mode need
constructive reachability and cannot follow from a partial invariant.

## Proof boundary and evaluation

The implemented judgments and their proof boundaries are summarized below.
`ObservationContexts.separated_result_iff` already identifies a nonempty,
encoded two-column relation satisfying the separating context with row
exchange. It is a resource-layer bridge. It does not provide a typing
derivation for the term that produced the relation. The existing
`LowContextType.low_context_ty_intro` gives an introduction rule at a
returned variable, not the entire open-function NI equivalence.

Source imports at baseline include classical choice/description,
functional extensionality, propositional extensionality and proof
irrelevance. Dependency use must be determined theorem by theorem with
`Print Assumptions`. Repository-local source scans alone do not establish
axiom-freedom. No solver response is a proof constant.

A benchmark counts only when the checker is invoked on its open program,
context and complete target. A missing invocation has no checker result
or timing. Keep inherited regression results separate from this count.

## Implemented and checked

| Entry point | What the check establishes |
| --- | --- |
| `Syntax.CTResultSep`, `IndexedTypeLaws.result_sep_denote_iff` | Native total-correctness type with a key at the surrounding binder depth. The inner judgment and separation on the fresh result extension are both required. |
| `ResultSeparationTransport.result_separation_transport` | Projected result equality transports the separating assertion across CoreLang terms. The extended let, application and substitution proofs use the existing fundamental theorem statement. |
| `ResultSeparation.total_separation_iff`, `completed_separation_mix` | Operational results on the original term characterize the completed-key product and row exchange. Must-termination recovers the full-input product. |
| `ResultSeparation.returned_key_refutes_separation` | Two admissible closed stores with different values for a returned key yield completed evaluations. Evaluation inversion excludes all matching runs at the first key. |
| `Typing.CT_ResultSepUniform`, `UniformResultSeparation.uniform_result_separates` | A common completed value implies native result separation at any well-scoped key. The rule separately requires ordinary typing for termination and the inner refinement. |
| `ProgramInference.check_context_type` | For a separation target, the checker can certify a uniform literal through lets and equal-result branches when it can establish the inner type. It can also open dependent arrow results, preserve their keys and use `ResultSeparationTyping.result_separation_subtype` to forget a separation constraint. |
| `RelationalEffects.effect_let_sound` | Two independently completed state-passing calls can be composed under a relational precondition on initial states and arguments and a postcondition on both returned observations and final states. `H8StatePassing.client_realizes_effect` instantiates this rule on the CoreLang client. The unified API exposes this kind of evidence through the annotated-context judgment. |

Two tests exercise the public checker on an open application. In
`SeparatedApplication.check_named_key` an abstract callback supplies a
dependent separation contract. In `UniformClient.direct_result_check` the
callback has an ordinary arrow contract. The checker establishes separation
because the client evaluates the callback and returns 7. The corresponding
`direct_result_derivation` is evidence for the native target. The wrong
inner return test demonstrates checker failure without asserting a security
counterexample.

### Reproduction

The baseline and implementation were built with Rocq 9.1.1 and stdpp
revision `217a887d0c954901247169ec9f0d28d8a2531350`. The baseline was
`f110a451e8fe1518ae75eb2c5892279019a39feb`. The subsequent base update
`e688d75` changed repository delivery instructions. With that toolchain
active, run the following Bash commands from the repository root.

```bash
rocq makefile -f _CoqProject -o Makefile
make -j4
loadpath=()
while read -r flag path name; do
  if [[ "$flag" == -R ]]; then loadpath+=(-R "$path" "$name"); fi
done < _CoqProject
rocq check -silent "${loadpath[@]}" ContextTyping.Soundness \
  ContextTypingExamples.Webstore ContextTypingExamples.P4GNI ContextTypingExamples.DependentApplication ContextTypingExamples.SeparationModes \
  ContextTypingExamples.H8StatePassing Denotation.ResultSeparation \
  Denotation.ProjectedResultProduct Denotation.IndexedTypeEquivalence \
  Denotation.UniformResultSeparation Denotation.ResultSeparationTransport \
  ContextTyping.ResultSeparationTyping ContextTypeLanguage.IndexedTypeExamples
```

For the existing Python prototype, install
`notes/fiber_refinement/requirements.txt` in a virtual environment, then
run `python -m unittest discover -s notes/fiber_refinement -v`.
All 14 tests passed with z3-solver 4.12.5.0.

`Print Assumptions total_separation_iff` reports a closed theorem.
`Fundamental` uses the repository's functional and propositional
extensionality, proof irrelevance, classical excluded middle and
constructive indefinite description. The native uniform-return checker
constructs Rocq proofs. It does not invoke an external solver.

### Full-target benchmark status

| Evaluation group | Required | Established by the new checker on full benchmark targets |
| --- | ---: | ---: |
| Positive NI/GNI programs | 17 | 17 (H1, H3, H4, H5, H6, H8 and H9 conditional; H2, G1, G3, G4, G6, G7, N1, N2, N4, N5) |
| Negative programs with validated counterexamples | 5 | 5 (G2, G5, H7, N3, N6) |

For G6 (ForEx p4_gni), `P4GNI.open_program_checked` calls
`check_security_type CompletedExecutions environment program target`.
The context binds a symbolic signed integer using the existing sign and
magnitude accessor representation. Its target is native Result Separation
of the natural observation from the secret input. The code performs the
signed comparison at runtime, then chooses 1 or 2 in one order or the
other. `BranchCoverage.infer_coverage` synthesizes the common range from
the code, checking both inclusions for the two arms. Let prefixes retain
their original evaluation. The proof requires a completed execution to
obtain a matching witness. There are no solver calls or supplied benchmark
invariants. `P4GNI.program_derivation` reconstructs the typing evidence.
`open_input_observations`, `signed_inputs_cover` and
`each_encoded_input_completes` establish observation correspondence and
inhabitation for every signed input. The source equivalence is checked
separately from type inference. The total checker returns Unknown for
this program. In one Rocq 9.1.1 `-time` run, elaborating, proving and
closing the completed status test took 0.046 s in total. The corresponding
total-mode status test took 0.004 s to the displayed precision.

For N4 (Webstore), `Webstore.direct_check` verifies the native
`CTDot {product_id} (CTPersist number)` target in completed mode. The
symbolic program allocates two cells, updates each address and reads the
first. Both inputs are ordinary Over bindings. The array is a CoreLang
read function and updates return a new read function. The verifier
normalizes deterministic let, beta and match redexes on the open term.
It checks that the returned symbolic variable belongs to the public key.
A finite search budget can produce Unknown. Every successful reduction
has a proof covering all closed input substitutions. The separate
`allocated_heap_observations` theorem relates the result to allocation
at any two fresh consecutive heap addresses, including heaps with other
cells. This check has no SMT calls, callback assumptions or annotations.
One Rocq `-time` run took 0.341 s to elaborate, prove and close the
completed status and 0.008 s for the total-mode Unknown. Print Assumptions
reports inherited proof irrelevance for the derivation and the heap
correspondence.

For N3 (RedSoundRSE), `RedShift.full_observer_refuted` runs the same
checker on an open recursive CoreLang loop. A public address reads one of
four final fields. `source_observations` covers every address and every
signed input. `full_source_NI_iff` proves that agreement at all addresses
is equivalent to agreement of complete source tuples. The generic checker
picks a free nonpublic column and replays two completed executions.
`reported_source_rows` checks that its concrete stores encode public
inputs (0,0,0), secrets 0 and 1, and identical address 0. The returned
observations are 0 and 1. This case uses no supplied invariant, external
solver or benchmark security theorem. A fuel limit or coinciding replay
results give no counterexample. The checker verifies erased typing of
binders and fixpoints structurally. Rocq 9.1.1 took 0.022 s to elaborate,
prove and close the Refuted status and 0.003 s for total-mode Unknown.
The scalar-to-source correspondence and equality of all fields are closed
under the global context. The admissible-world refutation uses inherited
proof irrelevance and functional and propositional extensionality.

For H7 (`ReentrantSchedule`), the parent and child call the same captured
closure. The state-passing implementation sequences both writes, the
callback and the final read. A preemption hook takes the parent read or
resumes the child with the same cell contents. `source_schedules` proves
exact agreement with the source parent-read prefixes for every signed
secret. The scheduler hints give the input codes for 2 and 0 and the
two schedules, before the child runs and just after its first write.
They supply no output or exclusion proof. `validate_missing` replays both
from the open checker input, then `excludes_result` checks every small
step reachable under secret 2 against the unmatched output 0. The
two-row input world denotes the declared context. Tests reject a common
output and an incomplete schedule. The checked witness also falsifies
the total security component via `witness_refutes_total_separation`.
Both modes returned Refuted (0.025 s completed, 0.032 s total in one
Rocq 9.1.1 run). No external solver was used. The source correspondence
and the implication from a validated witness to failure of the total
product are closed under the global context. The completed refutation
uses inherited proof irrelevance and functional and propositional
extensionality. This result concerns the parent's public read.

G4 and G5 both check the complete curried type
`CTArrow number (CTWand number (CTResultSep {#1} number))`.
`CompletedApplication.application_certificate` opens each binder at a fresh
column. It checks the lambda, the actual application and the opened body.
Their observations coincide for every store in every admissible argument
world, including unrelated columns. Ordinary arguments extend the comma
context and separating arguments extend the star context. Opening the
codomain uses the native indexed substitution. The equality decision on
logic-variable names now computes on bound and free names.

G4 (`FlipBit`) computes the signed comparison on the original two
arguments, sets the bit and nondeterministically flips or keeps it. Both
inputs remain symbolic. Branch coverage reconstructs both 0 and 1 at every
completing input. Completed checking returned Verified (0.029 s). Total
checking returned Unknown (0.006 s). No annotations or SMT calls are used.

For §5.4, `FlipBit.precise_target` keeps the arrow and wand and uses the
existing `precise_ty` intersection. Its predicate is membership in {0,1}
at bound column 0 with padding at 1 and 2 for the low and high inputs.
Opening each argument preserves the output slot. The completed rule
`CheckedCompletedPrecise` checks ordinary well-formedness and requires
an exact result set at **every** admissible store. `precise_row_iff`
relates that set to the predicate on each agreeing input/output row.
`precise_implies_separation` derives completed separation for any
well-scoped observation key by transferring a run to the other store.

The automatic rule handles fixed output ranges, including padding and
opening, disjunctions of constant equalities, numerical leaves checked in both directions, and conditionals
with a proved boolean guard and the same range on both branches.
A guard must produce a result on each input. The ordinary completed
separation rule also handles prefixes that might diverge, so it would
be insufficient for this Under obligation. `divergent_prefix` and
`missing_two` return Unknown. In `pooled_only`, at low 0, high 1 gives
only 0 while high 0 gives only 1. `pooling_rejected` returns Unknown
for that program. The unchanged G4 verifies in completed mode. Its
precise target remains Unknown in total mode.

G5 (`CoinAddition`) executes either signed addition or the unchanged public
input. The candidate secrets are 0 and 1 at public 0. Two supplied coin
choices guide replay. The checker independently excludes observation 1
under secret 0. `ProbeInputs.split_single_variation` establishes the
Cartesian product of the two argument projections, validating this witness
under the separating arrow. Completed and total modes returned Refuted
(0.028 s and 0.085 s). Both examples have separate correspondence theorems
for all signed arguments. Integer order and addition execute using the
existing fixed point and unary primitives; `NatIteration.iterate_correct`,
`IntegerOperations.less_integer_run` and `add_integer_run` prove the
operations for unbounded inputs. The benchmark timings include elaboration,
proof and closing the status assertions in one Rocq 9.1.1 run.

The native Dot proof now transports store-substituted inner denotations
through nondeterministic lets. The checker instantiates dependent Dot
keys at calls and introduces empty-key Dot. Completed public-fiber agreement is established by the structural, contract, and VC rules described below.

For total programs, `ProjectedResultProduct.native_separation_iff_product`
equates the native separation formula with the Cartesian product of the
input-key and output projections. Its assumptions require a scoped formula,
locally closed indices and term, key and term support inside the input
index, closed input values on the term support, and totality. It permits
additional correlated input columns and unbounded output capabilities.
Together with `IndexedTypeLaws.result_sep_denote_iff` this supplies the
product characterization of the relational conjunct of the native type.
`CT_ResultSepCovered` checks an upper bound and per-input coverage.
`IndependentResults.arbitrary_natural` checks an infinite output
capability for a closed generator in a context with a symbolic secret.

The executable completed-execution judgment covers separation of natural
Over results and public-fiber agreement for persistent natural Over results. A successful check carries no general claim of
inhabitation. In particular, the divergence regression is verified in
completed mode and Unknown in total mode. The status projection
returns Verified, Refuted or Unknown. For scalar NI, a deterministic symbolic
result naming an input outside the public key gives a counterexample when
the context contains ordinary unrestricted natural inputs joined by comma.
The constructed stores agree everywhere except the returned column. Both
satisfy the entire context in one admissible world. The witness records the
two completed reductions and different observations. The wrong-key Webstore
regression exercises this check, and an out-of-scope key yields Unknown.
Neither regression is an additional benchmark. The later milestones below cover higher-order state passing and a fragment of quantified integer matching. The N6 private-sort refutation is described in the sorting section.

For G6, both `Print Assumptions P4GNI.program_derivation` and
`Print Assumptions P4GNI.open_input_observations` report that the
proof is closed under the global context.

### Open integer expressions and correlated guards

`CoreLang.IntegerExpressions` describes an ANF fragment of CoreLang using
signed literals, variables, addition, less-than branches and fresh lets.
`integer_term_runs` proves that every final CoreLang observation is exactly
the symbolic interpretation, and that this observation is reachable for
every well-scoped integer input. `IntegerChecking.integer_world_result`
lifts this result to every store admitted by an integer context, including
worlds with extra columns. The public-result rule splits the symbolic paths,
uses only the declared public equalities, and reconstructs arithmetic
implications with Rocq's linear integer arithmetic tactic.

The same N1 CoreLang program checks against Dot/Persist, persistent output
with a persistent low input, and the native Over refinement with output
equal to twice the low input. The paired-run VC uses independent secret
inputs. The Low-to-Low rule extracts agreement from the singleton
projection of a persistent input in the denotation of its context. The
refinement rule constructs a qualifier row containing the actual low input
and output. Each of these three derivations takes arbitrary signed inputs
and needs no annotations. A proposed triple-low refinement returns Unknown.
The independent `source_observations` theorem equates program observations
with the original source computation in every admissible world.

The insecure prefix `first` is checked separately. An optional pair of
integer input rows proposes low 1 at both inputs and high 0 or 1. The
checker constructs an admissible numeric world, checks the two input
domains and public agreement, and reconstructs completions with results 1
and 2. This refutes the prefix without changing the result for N1.

| N1 check | Completed status | Rocq 9.1.1 time |
| --- | --- | ---: |
| Dot/Persist | Verified | 0.030 s |
| Low-to-Low | Verified | 0.083 s |
| Output equals twice low | Verified | 0.020 s |
| Output equals three times low | Unknown | 0.011 s |
| Leaking prefix | Refuted | 0.066 s |

Total mode returns Unknown for the full Dot target (0.003 s). The
operational integer expression theorem is closed under the global context.
The Low-to-Low derivation uses the existing classical choice and
extensionality dependencies of the persistent-context projection theorem.



### Unbounded draws and missing observations

`IntegerChoices.choice_term_exact` establishes both directions of the
open CoreLang semantics for deterministic integer leaves, conditional
branches, divergence and unbounded signed draws. Each draw executes
`op_natGen`. The signed decoder covers every natural code. For positive
separation checks, `ChoiceRanges.checks_exact` proves both directions
of an image equivalence. When a continuation may block, each legal
sample gets a checked image that can be empty. A witness must produce
the requested result on a completing path. For translations, the checker
evaluates each returning branch at sample zero to propose offsets. It
checks each proposed witness against the draw domain, the original guards
and the requested output. Even when every branch returns, different
results may require different inverses. For example, returning `d + 1`
for negative signed samples and `d + 2` otherwise produces every integer
except 1. The checker can use `z - 1` for `z <= 0` and `z - 2` for `z >= 2`.
Unused draws can yield a singleton image. For a deterministic return
function, the checker can also propose the set of allowed fixed points.
It must prove that every output is an allowed fixed point and that each
such point is reachable. This covers signed draws followed by a minimum
or maximum with a public bound. A conditional can check a
common image under both guards or select a different image per branch.
Both strategies must establish `ChoiceRanges.stable_on` for the public
columns.
[G1 and G3 derivations](compositional-integer-choices.md) show the
connection to the generated VC and the review regressions.
The negative rule replays two supplied draw sequences and separately
proves that *every* draw at the first input
misses the second observation. A draw leading to divergence contributes
no completed output.

`UnboundedInteger.shift_verified` checks G1 in a single symbolic high
input context against native separation of the high input and the integer
output. Its generated witness chooses the desired observation minus the
current high input. G2 uses the same target and addition, with a runtime
upper-bound check before addition. The proposed rows have high inputs
10 and 11, and each execution draws 9. The checker reports 19 and 20,
then proves that high 10 cannot produce 20. Both benchmarks have separate
equivalences with their original source computations for all signed inputs.

| Program | Completed mode | Total mode |
| --- | --- | --- |
| G1 | Verified, 0.031 s | Unknown, 0.054 s |
| G2 | Refuted, 0.211 s | Refuted, 0.319 s |

These historical timings include elaborating, proving and closing the
assertions with Rocq 9.1.1 before the local image rules were introduced.
The core operational proof is closed under the global context.
G1's world-level coverage uses inherited proof irrelevance. G2's
counterexample additionally uses the existing functional and propositional
extensionality assumptions. No solver axioms were introduced.


### Conditional separation for a public natural minimum

G3 (`PublicMinimum.conditional_separation`) checks the native nested
target `CTDot {low} (CTResultSep {high} number)`. Its outer Dot takes an
actual nonempty fiber of the input world. The separation proof exchanges
completed observations within this fiber using the equality of the public
column. Extra correlated columns are allowed. No precomputed output range
or user-supplied matching function enters the checker.

The low input is an unsigned natural and high is a signed integer. The
verified `natural_integer` conversion preserves the former before signed
comparison. In both branches `op_natGen` supplies an unbounded natural
draw. One branch adds it to low; the other returns the maximum of the draw
and low. The first branch proposes the interval starting at low.
The checker verifies both branches against it. For an observation z in
the interval, the respective witnesses are z minus low and z. The public
equality transfers interval membership between input rows.
`source_observations` is an equivalence with the original ForEx
computation for every natural low and signed high. Before the local
image rules, the completed assertion took 0.249 s in Rocq 9.1.1 and
the total-mode Unknown took 0.002 s. Both operational conversion
theorems are closed under the global context. The world-level coverage and source
correspondence use inherited proof irrelevance.

### Modular state/effect checking for the lambda service

An effect context contains ordinary erased declarations, relational
contracts for the input columns, and a checked public observation of
the result. The same `check_security_type` entry point accepts ordinary
and effect-annotated contexts. Its evidence has the judgment for the
actual context form. A successful annotated judgment is conditional on
the callback contracts. Its world has the basic erased typing, and every
pair of stores in the same public fiber must meet the relational declarations.
This permits partially returning callbacks. Only their completed calls
enter the security conclusion.

An atomic annotation denotes a binary predicate on closed, locally
closed values. The relational arrow requires that applying the actual
two closures to related arguments produces related completed results.
`EffectInference.infer_effect` synthesizes the result contract of each
application, introduces the actual returned value at a fresh let binder,
and continues on the opened body. Contract erasures must agree with the
ordinary declarations. Matching uses structural contract inclusion, with contravariant arrow domains and covariant results. The observer law converts a relation on *return values*
into a defined public output; it has no program or execution premise.
`effect_contract_arrow` introduces the curried contract from an existing
`state_effect_contract` realized by the callback.

H8 passes the original open `H8StatePassing.body` with both callbacks
abstract. The source input representation includes the public initial
state projection as a ghost column. The observed return decodes the
boolean and final state, then reads the public projection of that state.
`ServiceEffects.view_encoded` proves the observation law for every
encoded source return. `source_rows` derives the paired-input assumptions
from the two original abstract contracts, including arbitrary secrets,
and `source_public_pair` recovers the full source observation from the
inferred contract. The state relation allows different private components.
No benchmark security theorem enters the checker.

The completed assertion took 0.005 s in Rocq 9.1.1. Removing the
intermediate state invariant returns Unknown (0.004 s). Total mode returns
Unknown (below 0.001 s at the displayed precision). The contract inference
and curried introduction proofs are closed under the global context. The
conditional world-level judgment uses inherited proof irrelevance.

### Dependent cell and privileged report

H4 checks `DependentCell.program` at Dot on the empty support of a
persistent natural result. It allocates a cell with a private signed
payload, passes the actual cell to the callback, and dereferences the
returned cell. The relational callback contract preserves flag agreement
and payload agreement when the flag is false. A true flag returns the
signed constant 42. Private payloads can differ. The helper contracts
follow from CoreLang executions. `heap_observations` establishes both
directions of correspondence for any fresh address and any callback
implementing the source heap relation. Other heap cells are unrestricted.

H3 checks `PrivilegedReport.program` at Dot on the encoded initial
(report, public state) pair of a persistent natural observation. The
worker receives the report read through the reference and the actual
initial state. The privileged arm uses signed addition of the secret.
Both arms undergo erased type checking. The relational checker follows
the selected arm of the literal guard. `source_binding` derives the
worker annotation from its source contract. `source_observations`
proves that all completed observations in both representations agree,
for arbitrary reports, secrets, and implementations satisfying the
representation law. A state observer reads the public component.

In Rocq 9.1.1 the completed checking tactic took 0.002 s for H4 and
0.005 s for H3. The total-mode checks returned Unknown in less than
0.001 s at the displayed precision. The contracts allow partial callbacks.
Neither example called an external solver. The generic inference proof,
both completed verdicts, and the checked heap and report correspondence
theorems are closed under the global context.

### Choosing between callbacks and overwriting a captured cell

For H9, each callback separately preserves the public projection of its
input state. At any binary relation P, the preserving-function annotation
gives two unary obligations. A left call from x to u takes P(x,y) to P(u,y).
A right call from y to v takes P(x,y) to P(x,v). Applying these facts in
sequence gives P(u,v), even when a secret conditional selects different
closures. The descriptor is an annotation on ordinary function values.
The rule for a secret conditional returning values checks that their
contracts agree and factor into independent left and right obligations.
An ordinary relational arrow fails this test. Two different constant
callbacks can each respect public equality while returning distinct constants.

The symbolic client in `CallbackSelection.program` selects the function,
then applies the actual selected closure to the state. Its target uses the
initial public state as its Dot support. `source_observation` covers both
directions for the full public pair (final public state, unit).
`callback_binding` derives both unary obligations from each original
frame condition. Removing the frame annotations gives Unknown.

For H6, `OverwriteFrame.program` allocates the secret cell, overwrites it
with the signed value 1, and calls the abstract effect on the new state.
The singleton annotation for literals lets the callback specify its frame
just at the input it receives. The inferred result also has that singleton
annotation. The target is persistent public agreement with empty Dot
support. Omitting the write makes the input contract unprovable.
`heap_observations` relates the checked state updates to both writes on
one arbitrary fresh address in the original heap.

H6 and H9 each took 0.001 s for the completed verdict in Rocq 9.1.1.
Both total-mode checks returned Unknown in less than 0.001 s at the
displayed precision. No external solver was called. The inference,
cross-selection, source correspondence and completed verdicts audited
for these two cases are closed under the global context.

### Checking a recursive iteration invariant

The derived CoreLang fixed point `NatIteration.iterate` is typed by a rule
parametric in the accumulator relation. The seed satisfies the invariant
and the input count has equal public values. To check preservation, open
the step lambda at a fresh variable bound to the invariant, and check its
actual body. `iterate_completions` factors the operational semantics into
one step application per successor; it works for partial and nondeterministic
step functions. `invariant_iteration` uses this factorization on both runs.
The body obligation and erasure check refer to the very lambda that occurs
in the input program.

H2 (`PrivateLength.program`) reads an element of the private list at the
current counter, calls its concrete increment callback, and passes the
returned counter to the next iteration. The seed is zero. The Dot support
contains only the length, with a separate private reader holding every
encoded element. `IndexedList.read_list` proves that each read executes
ordinary CoreLang indexing. The callback contracts and input representation
are established for every pair of equal-length source lists. The checker
does not require equal elements or an exact arithmetic result for the
recursive call. `heap_observations` relates all completed counts to the
original heap traversal at every fresh address.

The completed H2 check took 0.001 s in Rocq 9.1.1. Removing public length
or allowing the step to return a secret counter gives Unknown (0.001 s
each). Total mode returns Unknown in less than 0.001 s at displayed
precision. The generic iteration theorem, list indexing, completed check
and heap correspondence are closed under the global context.

### Exception-aware traversal

H1 uses the same recursive accumulator check as H2 and composes its
result with a final field read. The accumulator holds the actual number
of calls, an injective error tag and the state returned by the callback.
On a live iteration the program reads the next private element, invokes
the curried callback on the current state, and stores the new answer.
Once an exception is present, the remaining iterator steps return the
same accumulator without further reads or callback invocations.
The public Boolean rule checks both arms of a synchronized conditional.
The exception contract permits different final private states.

The checked term is `ExceptionTraversal.program`. Its Dot key contains
the list length and a ghost encoding of the requested observation field
and initial public state. The complete private list and state stay in
other columns. `callback_binding` derives the input arrow from the source
contract; only valid element and state representations enter its premise.
`source_rows` establishes the remaining context obligations.
`source_observations` proves correspondence in both directions, including
a partial callback or early exception. `public_components` proves that
agreement at all public field choices is equivalent to equality of the
full (count, exception, public state) tuple.

The completed check took 0.009 s in Rocq 9.1.1. Removing the exception
agreement annotation returned Unknown in 0.051 s. Total mode returned
Unknown in less than 0.001 s at the displayed precision. No solver call
or exact callback summary was needed for typing. The generic inference
and let composition, H1 verdict, callback introduction, source
correspondence and field equivalence are closed under the global context.

### Register-loop invariant and the RedSoundRSE counter

`RegisterIteration` compiles register reads, a captured input, signed
arithmetic and conditional updates to ordinary CoreLang functions.
An iteration evaluates each field against the incoming state and builds
a new indexed record. Its final field selector is a symbolic input.
`loop_run` relates every completed scalar read to iteration of the
corresponding register transition, for arbitrary iteration counts,
expressions and signed inputs.

The `RegisterBounds` annotation gives the accumulator shape and optional
lower bounds. The checker validates initialization, preservation, and
equality of every next register across arbitrary captures from the same
invariant state. Rocq's arithmetic tactic reconstructs these verification
conditions. `register_induction` extends them to any number of iterations.
`check_register_agreement` proves the native completed Dot/Persist judgment.

N2 checks 100 iterations starting at (0,2,100). On an active iteration
the program increments the index by two and x by one. The write of the
secret to w is conditional on x being at most zero. When the outer test
fails, all fields stutter. The only arithmetic annotation is x ≥ 1.
The Dot key is the symbolic field address. `while_observations` verifies
the actual source while loop in both directions, and `all_components`
shows that agreement of every field read is equality of all three public
fields. No outcome or trace was supplied to the checker.

In Rocq 9.1.1, typeclass elaboration for the completed check took 0.019 s,
and its verdict tactic took 0.001 s. Total mode returned Unknown (0.003 s
elaboration, less than 0.001 s for the tactic). Claiming x ≥ 100 for a
seed with x = 99 returned Unknown (0.008 s and 0.046 s respectively).
The operational loop theorem, invariant induction, checker verdict and
source correspondence are closed under the global context. The world
typing proof uses inherited proof irrelevance.

### H5 modular memoization

`MemoTraversal.component_checked` checks public data flow through the full
open client. Its `history_pair` relates equal saved values and histories.
`cache_checked` additionally checks the open iterator with a step contract
on `cache_pair`. Stage zero is the uninitialized seed with empty tails and
zero fields. Every positive stage requires saved = g(key). The generic
`iteration_by_contract` rule checks the seed and the step's invariant
type, then uses the same step closure at every iteration.

`update_contract` discharges this contract for the actual update body.
`answer_graph` uses the callback graph on the seed and on misses. On
hits it transports the previous graph along key equality. The write
retains the returned private state and the full history. `valid_loop_rows`
supplies all the required bindings and `same_loop` proves equality after
substitution with the original program. `wrong_cached_answer` rejects two
copies of a stage-one entry holding 1 at key 0 for constant-zero g.
Changing the step's codomain gives Unknown in `unpreserved_step`.
It invokes the callback on zero to seed the cache, including for an empty
request list. Each subsequent iteration compares the requested key with
the cached key. A hit reuses the saved answer and private state. A miss
calls the callback and saves the new answer and private state. The state
retains all previous frames, so an arbitrary public index reads an
answer from the actual ordered output. `all_answers` proves that agreement
on these observations is equivalent to equality of the whole answer list
at the shared public length.

The modular premise says that every completed callback on key q returns
g(q), for one shared function g. It permits partial, nondeterministic
callbacks and different private states. `callback_binding` derives the
checked contract from this premise. `source_observations` relates runs to
the original memoization client in both directions. The program uses
ordinary CoreLang applications and lets to evaluate the cache operations.
`StateExpressions.reader_exact` proves the compilation of record
expressions preserves every completed outcome.

The [evaluation](security-checker-evaluation.md) measures the full
client and the iterator invariant separately.

### G7 masked linked-list traversal

The public fiber key is the traversal length. The private column contains
the complete immutable input list encoded with zero for nil and a
positive natural for each cons. Each iteration takes the head and tail,
adds the signed head to the running sum, draws an unbounded integer,
XORs it with the sum, and constructs a fresh cons whose tail is the
previous output. The program returns one scalar encoding the entire
ordered result. `PackedList.list_code_injective` and
`MaskedTraversal.codes_injective` establish injectivity, including for
empty lists and negative elements. `heap_observations` relates all
completed runs in both directions to source pointer traversal and
allocation at fresh nodes in the output heap.

`FullDraw` is a library contract on one unary mask operation. Its XOR
instance constructs a matching integer for every requested output at
the current sum. The code for XOR is a fixed point on signed bit pairs
derived from existing CoreLang operators. Its correctness theorem holds
for all signed inputs. `match_iteration` lifts the local witness through
a loop. At every step it extends the same matching execution, preserving
the whole public prefix while its private accumulator can differ.
The checker checks the public length and applies this rule under native
Dot and Result Separation. The rule works for all private scalar inputs,
including length and list encodings that did not originate from a source
list. Source equivalence uses the actual length of the represented list.

In one Rocq 9.1.1 run the completed and total-mode verdicts took 0.155 s
and 0.004 s to elaborate. Erasing the public length or replacing the
draw with identity gave Unknown in 0.038 s and 0.002 s respectively.
All four verdict tactics took less than 0.001 s. The XOR computation,
draw contract, relational induction, computed verdict, source and heap
correspondences are closed under the global context. The world-level
fiber typing theorem inherits proof irrelevance.

### N5 and N6 ordered reviewer notifications

Both clients assemble private reviewer IDs and complete public records
at runtime, perform stable insertion sort, and return the entire list of
public payloads. A payload stores its signed paper ID and the ordered
list of natural author IDs. The public comparator first compares paper
IDs and breaks ties lexicographically on the author list. N5 lifts that
comparator through the public projection. N6 compares signed reviewer
IDs first and uses the public comparator on ties. Every cons and every
comparison is an ordinary CoreLang computation.

`StableListSort.sort_run` accounts for insertion into the sorted tail,
including ties and duplicate elements. `notify_projection` proves that
projecting before or after sorting by a projected comparator gives the
same ordered list. The checked client passes the result of the sorting call to the projection
through an ordinary let. The input contract `attach_columns` describes
how paired input streams represent rows. The existing runtime fuses
attachment and sorting. `sorted_rows` consumes the attachment proof
and a supplied comparator contract. `project_list` and `return_list`
compose with any inferred list result. Projection through a sort on
payloads reduces to the public column via `sorted_projection` and
`attach_projection`. A second client supplies a constant identifier
stream, a lexical comparison and two projections. The identity-let
regression checks the original public result through an extra binding. The negative rule accepts two
proposed input rows, checks membership and public agreement, and replays
both outputs using the proved operational semantics. Swapping identifiers
0 and 1 while keeping public records (0,[]) and (1,[]) in their original
order makes N6 notify them in the opposite order. Repeating the same
input twice produces Unknown. `ReviewerNotifications.public_observations`
and `private_observations` give both source correspondences for arbitrary
lists. `all_notifications` proves injectivity of the full observation.

For new clients use `sort_client cmp pub priv`, which expands to
`tlete (tapp (sort_rows cmp) (columns pub priv)) (tapp payloads (vbvar 0))`.
The earlier `tapp (notifications cmp) (cons_slot pub (cons_slot priv nil_reader))`
wrapper has an operational specification in `notifications_run`, but the
checker does not unfold arbitrary reader applications. It returns Unknown
for that wrapper with either benchmark comparator. The independent
[import regression](../ContextTyping/examples/CheckerOrderImport.v) checks
that importing `SecurityChecker` registers the standard comparator
contracts. Negative checks still need candidate rows from the caller.

The completed checks verify N5 and refute N6. Total mode returns Unknown
for N5 and Refuted for N6. The repeated-input control yields Unknown.

### Quantified verification conditions and certificate reconstruction

`QuantifiedVC.runs` translates returns, signed and natural draws, named
lets, and path tests to formulas over two sets of integer variables.
`runs_correct` proves equivalence with completed observations. `mix`
requires a completed left execution and a completed right execution
before requesting a fresh matching left execution. `agreement` compares
the two existing observations. A successful proof of either formula
enters the ordinary checker through `QuantifiedChecking`. Keys are the
actual free columns of the target. Expressions include integer arithmetic,
conditionals, numeric encodings and pair projections. Formulas include
boolean operations, existential, universal and let binders.

`symbolic_qual` embeds this fragment into a native qualifier by
existentially projecting onto a declared support. `synthesized_choice`
keeps the input columns and the result binder. `synth_choice_over`
certifies that each completion satisfies the inferred refinement.
`subtype_completed_over` weakens the refinement using a checked
implication at identical support. An uninterpreted native predicate
continues to require its own evidence.

With Z3 on PATH in the Rocq toolchain, build the project and run:

```bash
python3 tools/check_quantified_vc.py ContextTypingExamples.QuantifiedObligations \
  QuantifiedObligations.obligation --smt2 /tmp/match.smt2 --certificate /tmp/CheckedVC.v
```

The driver exports the named Rocq formula to SMT-LIB, checks the
negation, and attempts proof reconstruction against the original formula
after an unsat response. The generated file contains an ordinary
`Certificate` instance and can be imported by a client of the checker.
Loading the generated certificate changes the partial signed-shift check
from Unknown to Verified. Negative secret inputs have no completed run.
`Print Assumptions` reports no assumptions for the reconstructed instance.
Rocq checks the original obligation even if the solver or serializer is
wrong. A model of the negated VC produces Unknown for this proof request.
A security refutation still requires a separate operational counterexample.

For the successful partial shift, Z3 made one call and reconstruction
succeeded. The invalid universal bound made one call and returned
`invalid_vc`. The valid parity partition made one call and returned
`proof_reconstruction_failed`. Its integer-division witness is outside
the affine reconstruction heuristic. A zero solver budget returned
`solver_timeout` before invoking Z3. These four integration probes are
separate from the 22 program benchmarks.
