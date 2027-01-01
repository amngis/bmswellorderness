import Pattern.Main

namespace BMSInterface

/-- Termination of the canonical BM4 implementation formalized in
bms-elem-pattern: every expansion sequence from a standard array reaches the
empty array. -/
def BM4Terminates : Prop :=
  ∀ {r : Nat} {A : BM4.Arr r}, Pat.Std r A →
    ∀ n : Nat → Nat, ∃ T : Nat, (BM4.seq A n T).len = 0

/-- The verified termination theorem imported from bms-elem-pattern. -/
theorem BM4Terminates_holds : BM4Terminates := by
  intro r A hA n
  exact Pat.terminates hA n

namespace BMSWrapper

/-- Interface for the remaining wrapper-decomposition bridge. -/
structure BM4WrapperDecomposition where
  decompose : Prop

end BMSWrapper
