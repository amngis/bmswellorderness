import BmsWrapper.BMS
import BmsWrapper.Wrapper

namespace BMSWrapper

open BMS

/-- A BM4 wrapper encoding supplies a forest label order and an encoding of
arrays such that every one-step BM4 expansion is one guarded wrapper step. -/
structure BM4WrapperEncoding (r : Nat) where
  Label : Type
  labelLt : Label → Label → Prop
  unfoldSpec : UnfoldSpec Label
  encode : BMS.Array → Forest Label
  hLabelWF : WellFounded labelLt
  hGuard : StrictUnfold labelLt unfoldSpec
  hStep : ∀ (A : BMS.Array) (N : Nat), A ≠ [] →
    WrapperStep labelLt unfoldSpec (encode A) (encode (BMS.expand r N A))

namespace BM4WrapperEncoding

variable {r : Nat} (E : BM4WrapperEncoding r)

/-- The termination-oriented relation induced by one BM4 expansion. -/
def ExpandStep (target source : BMS.Array) : Prop :=
  source ≠ [] ∧ ∃ N, target = BMS.expand r N source

/-- If an array has a wrapper encoding, its expansion relation is well-founded.
This is a direct transport of the already checked wrapper well-foundation
theorem along E.encode. -/
theorem expandStep_wellFounded (E : BM4WrapperEncoding r) :
    WellFounded (ExpandStep (r := r)) := by
  let wrapperWF :=
    wrapper_wellFounded E.Label E.labelLt E.unfoldSpec E.hLabelWF E.hGuard
  have lifted : WellFounded
      (InvImage (fun smaller larger =>
        WrapperStep E.labelLt E.unfoldSpec larger smaller) E.encode) :=
    InvImage.wf E.encode wrapperWF
  refine Subrelation.wf (q := ExpandStep (r := r)) ?_ lifted
  intro target source h
  rcases h with ⟨hne, N, rfl⟩
  exact E.hStep source N hne

/-- The array obtained after finitely many expansion choices. -/
def expandSeq (A : BMS.Array) (choices : Nat → Nat) : Nat → BMS.Array
  | 0 => A
  | t + 1 => BMS.expand r (choices t) (expandSeq A choices t)

/-- Every expansion sequence driven by any encoding reaches the empty array. -/
theorem terminates (E : BM4WrapperEncoding r) (A : BMS.Array) (choices : Nat → Nat) :
    ∃ T, expandSeq (r := r) A choices T = [] := by
  classical
  by_contra hnever
  push Not at hnever
  have hchain : ∀ t,
      ExpandStep (r := r)
        (expandSeq (r := r) A choices (t + 1))
        (expandSeq (r := r) A choices t) := by
    intro t
    exact ⟨hnever t, choices t, rfl⟩
  have hacc : Acc (ExpandStep (r := r)) A := (E.expandStep_wellFounded).apply A
  have noInfinite :
      ∀ (a : BMS.Array), Acc (ExpandStep (r := r)) a →
        ∀ f : Nat → BMS.Array, f 0 = a →
          (∀ t, ExpandStep (r := r) (f (t + 1)) (f t)) → False := by
    intro a ha
    induction ha with
    | intro a _ ih =>
      intro f hf0 hstep
      subst a
      apply ih (f 1) (by simpa using hstep 0) (fun t => f (t + 1)) rfl
      intro t
      exact hstep (t + 1)
  exact noInfinite A hacc (expandSeq (r := r) A choices) rfl hchain

end BM4WrapperEncoding
end BMSWrapper
