# BMS wrapper well-foundedness

Lean 4 formalization of wrapper-based well-foundedness for the Bashicu
Matrix System (BM4), together with the accompanying proof manuscript.

## Contents

- `BmsWrapper.lean` and `BmsWrapper/`: Lean sources
- `paper/proof.tex`: complete natural-language proof (17 pages)
- `paper/proof.pdf`: compiled proof manuscript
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
  well-foundedness convention. The proof ranks nodes by
  `(tree height, ordinal label rank)` and applies the Dershowitz-Manna
  multiset order.
- `BMS.lean`: concrete BM4 columns, parent/ancestor tables, candidate
  selection, and one-step expansion.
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
