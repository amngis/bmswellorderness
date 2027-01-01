# BMS wrapper well-foundedness

Lean 4 formalization of wrapper-based well-foundedness for the Bashicu
Matrix System (BM4), together with the accompanying proof manuscript.

## Contents

- `BmsWrapper.lean` and `BmsWrapper/`: Lean sources
- `paper/proof.tex`: complete natural-language BM4 proof (18 pages)
- `paper/proof.pdf`: compiled BM4 proof manuscript
- `paper/pure-combinatorial.tex`: pure combinatorial distinguished-set proof from epsilon_0 to BHO, graded Omega_n hierarchy, and BM4 bad-part context iteration
- `paper/pure-combinatorial.pdf`: compiled pure-combinatorial backbone
- `lakefile.toml` and `lake-manifest.json`: pinned dependencies

## Lean project

The project uses Lean `v4.30.0`. Dependencies are pinned to specific revisions:

- Mathlib `v4.30.0`
- `koteitan/bms-elem-pattern`

To fetch the prebuilt Mathlib cache and build:

```bash
lake exe cache get
lake build
```

The source modules build with no `sorry`, `admit`, or user-declared axioms.
The kernel-checked wrapper proof depends only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Formalization status

- `GradedForest.lean`: finite ordered forests, the graded hierarchy, the
  structural subforest relation, and its well-foundedness.
- `Wrapper.lean`: wrapper reduction, strict-unfold guard, height preservation,
  and well-foundedness under the guard. The termination relation is oriented as
  `fun smaller larger => WrapperStep larger smaller`, matching Lean's
  well-foundedness convention. Nodes are ordered directly by a bundled
  well-founded strict partial order on labels and by tree height; no ordinal
  rank is used.
- `PureCollapse.lean`: constructive finite-iteration collapse theorem. Adding
  symbols whose reducts are all finite iterates of a context preserves
  well-foundedness. This theorem does not depend on any axioms.
- `PureLabelTermination.lean`: generic combinatorial bridge from any
  `BM4.LabelSystem` with labels on the initial staircase arrays to
  termination of every standard BM4 expansion sequence. It contains no
  ordinal-valued label construction.
- `BMS.lean`: concrete BM4 columns, parent/ancestor tables, candidate
  selection, and one-step expansion.
- `BM4Context.lean`: concrete bad-part copy contexts and proof that a BM4
  expansion with an existing highest parent is a finite iteration of that
  fixed context.
- `BM4WrapperBridge.lean`: transports any wrapper forest encoding satisfying
  `StrictUnfold` to well-foundedness and termination of BM4 expansion.
- `Examples.lean`: executable regression examples, including the expanded
  form of `(0)` with the three-row matrix
  `(0,0,0)(1,1,1)(2,1,0)(1,1,1)`.
- `BMSInterface.lean`: interfaces with the verified full-row BM4 termination
  theorem from `koteitan/bms-elem-pattern`.
- `Translation.lean`: concrete coordinate encoding into the graded hierarchy.

The generic wrapper theorem is proved under its explicit `StrictUnfold`
guard. Establishing that guard for BM4 through the wrapper translation remains
a separate proof obligation. The local executable `BMS.expand` is tested on
examples but is not yet formally proved equivalent to the imported canonical
BM4 implementation.
