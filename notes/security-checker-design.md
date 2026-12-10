# Checking NI and GNI on open CoreLang terms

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

For native types the proposed clauses are those of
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

The proposed judgments and algorithm above are design obligations.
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
