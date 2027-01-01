# Pure combinatorial route: current research status

This note records the exact state of the two remaining obligations for a
purely combinatorial BM4 well-foundedness proof.

## What is already proved in this repository

- `BmsWrapper/PureCollapse.lean`: adjoining formal limit symbols whose
  one-step reducts are all finite iterates of a context preserves
  well-foundedness.  The proof is constructive and uses no axioms.
- `BmsWrapper/Wrapper.lean`: the general wrapper well-foundedness theorem is
  proved directly from a bundled well-founded strict partial order, tree
  height, and the Dershowitz--Manna finite multiset order.  No ordinal rank is
  used.

## Obligation 1: finite reflection / cofinality for the new relation

In `koteitan/trio`, the three-row cofinality statement is proved without
remaining proof obligations:

- `lean/Core.lean:4592`: `argDomCoreOn_ST_TS`
- `lean/Core.lean:4598`: `argDomCore_holds`
- `lean/Core.lean:4602`: `trio_cofinality`

The productive proof shape is the predicate `ArgDomCoreOn`:

- prove it first for the diagonal generators;
- prove it is preserved by the copy/shift operation;
- prove it is preserved by expansion;
- conclude it for every standard object by induction on generation.

This is a direct template for the label-system extension.  The target theorem
in our setting should be phrased using collapse contexts and finitely many
already-built terms, rather than ordinal elementary substructures.

## Obligation 2: BM4-to-collapse translation

The three-row translation between countable standard extended Buchholz terms
and standard Trio matrices is formally proved in `koteitan/trio`:

- `ebp2bms/lean/Inverse/Correspondence.lean`
- as a bijection `toTrio` / `toPsi`;
- order is preserved;
- reachability by finite expansions is preserved in both directions;
- cofinality is proved in both directions;
- ranks agree with the ordinal term values.

Two important corrections to our earlier proof target follow from this work.

1. Exact one-step commutation is false.  The same repository proves
   `not_one_step` and `reverse_not_one_step`.  One matrix expansion can
   correspond to several term steps, and conversely.  Therefore the correct
   translation lemma is a **cofinal reachability simulation**, not
   `Phi(A[N]) = Phi(A)[N]`.
2. The three-row translation relies on established ordinal well-foundedness
   results from `googology-lean` (`bm4_wf`, `exbOT_wf`, rank and
   cofinality).  It proves the structural correspondence but is not itself a
   pure combinatorial termination proof.

## The still-open constructive core

The constructive termination proof of the Trio Sequence System in
`koteitan/trio` is explicitly marked incomplete.  Its current status reduces
the entire remaining gap to one closure/substitution statement:

- `STATUS.md`: the remaining open kernel is `Subst1`;
- the critical object is
  `psiI = (0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)`;
- membership of this object in the generated class is equivalent to the
  remaining `Subst1` closure property;
- `Lift1` and expansion do not commute when the bad root is the root; this
  mismatch is the mathematical content of the remaining gap.

Consequently, a purely combinatorial proof for three rows is itself still an
open research target in the public formalization.  Arbitrary-row BM4 includes
this as a special case.  We must not claim that replacing ordinals by
`Omega`/`psi` automatically proves well-foundedness: the hard remaining step
is precisely the constructive closure `Subst1`.

## Revised proof plan

1. Port the induction shape of `ArgDomCoreOn` to the finite collapse terms.
2. Replace exact step commutation by cofinal reachability simulation.
3. Prove the three-row `Subst1`/Lift1 closure core first.
4. Only after the three-row core is closed, formulate the row-by-row collapse
   extension and formalize the induction from `r` rows to `r+1` rows.


## Pure-combinatorial route from epsilon_0 to BHO

The missing bridge is not obtained by evaluating formal Omega terms in actual
ordinals.  The syntactic template is Buchholz's distinguished-set method,
implemented without any ordinal valuation in `koteitan/trio`:

- `Ytosk/lean/Ytosk/Dist.lean`
- `Ytosk/lean/Ytosk/WF.lean`
- mathematical account: `Ytosk/wf.md`

### Terms and local order

Start with finite Cantor trees for epsilon_0, replace the distinguished object
limit atom omega by the class atom Omega, and close under the collapse
constructor.  Standard terms are finite nonincreasing sums

    T ::= 0 | psi_nu(a) + c,

where the subscript, argument, and finite remainder are again finite terms.
The strict order is defined syntactically by lexicographic comparison of
subscript, argument, and remainder.  No ordinal evaluation is used.

### Finite closure C^alpha(X)

For a class X of terms and a term alpha, C^alpha(X) is the least finite
closure containing 0 and the elements of X below alpha, and closed under:

- finite sums;
- the class-atom constructor nu -> Omega_nu;
- collapse terms psi_nu(b) whose target lies above alpha.

Because the syntax and every clause are finite, membership in C^alpha(X) is a
finite derivation.  The proof uses only induction on the size of that
derivation.

### Distinguished sets

Let WP(Y) be the accessible/well-founded part of a set Y under the syntactic
order.  A set X is distinguished when, whenever alpha is below an element of X,

    WP(C^alpha(X)) below alpha^+  =  X below alpha^+.

This replaces transfinite induction by a local correctness condition about
finite closures.  Let W be the union of all distinguished sets.

The syntactic lemmas then prove, by induction on finite term size and finite
closure derivations:

1. every distinguished set is well-founded;
2. two distinguished sets agree below a common bound;
3. W is itself distinguished and well-founded;
4. W is closed under Omega_nu and under collapse psi_nu(a);
5. every standard finite term belongs to W;
6. therefore the syntactic order on all standard terms is well-founded.

There is no ordinal-valued rank in the final argument.  The only non-finite
ingredient is the usual classical logic used to take a minimal element of a
nonempty set of terms.

### Relation to the omega-to-Omega hint

The epsilon_0 proof is precisely the fragment without the class atom and
collapse operator.  Replacing the distinguished limit atom omega by Omega
changes the term grammar to the class-level grammar.  The collapse operator
psi then returns terms to the object level.  The distinguished-set lemmas are
the syntactic replacement for the induction over epsilon_0: finite closure
derivations play the role of finite CNF trees, and accessibility of a largest
distinguished set replaces an ordinal-valued interpretation.

This closes the general logical step epsilon_0 well-ordering -> BHO
well-ordering purely syntactically.  It does not by itself close the separate
BM4-specific translation and the constructive Trio closure core.


## Lean bridge added for pure labels

`BmsWrapper/PureLabelTermination.lean` formalizes the downstream half of the
pure route:

- a label system is any `BM4.LabelSystem r`;
- the only extra hypothesis is that every initial staircase array admits a
  stable label;
- `terminates_of_pureLabelSystem` then proves that every standard expansion
  sequence with `r` rows reaches the empty array.

The module contains no `Ordinal` or `IsWellFounded.rank`.  Its remaining
external input is precisely a pure combinatorial construction of a
`BM4.LabelSystem r` together with stable staircase labels.
