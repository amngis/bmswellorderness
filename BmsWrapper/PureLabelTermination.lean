import Bm4.Label

open Classical

namespace BMSWrapper.PureLabelTermination

open BM4

/-- The standard staircase array (0,...,0)(1,...,1)...(n,...,n) with r rows. -/
def stair (r n : Nat) : Arr r := ⟨n + 1, fun i _ => i⟩

/-- Standard arrays are obtained from staircase arrays by finitely many expansions. -/
inductive Std (r : Nat) : Arr r → Prop where
  | init (n : Nat) : Std r (stair r n)
  | step {A : Arr r} (N : Nat) : Std r A → Std r (expand A N)

/-- A pure label system needs only stable labels on the initial staircase arrays. -/
def InitialStairs {r : Nat} (S : BM4.LabelSystem r) : Prop :=
  ∀ n, ∃ f, Stable S (stair r n) f

/-- Every nonempty standard array receives a stable label from any label system whose
initial staircase arrays are labelable. -/
theorem std_stable {r : Nat} (S : BM4.LabelSystem r) (hInit : InitialStairs S)
    {A : Arr r} (hA : Std r A) (h0 : 0 < A.len) :
    ∃ f, Stable S A f := by
  induction hA with
  | init n => exact hInit n
  | @step A N hA ih =>
      by_cases hlen : A.len = 0
      · rw [expand_of_len_zero hlen] at h0
        omega
      · obtain ⟨f, hf⟩ := ih (Nat.pos_of_ne_zero hlen)
        obtain ⟨g, hg, _⟩ := descent S hf (Nat.pos_of_ne_zero hlen) N h0
        exact ⟨g, hg⟩

/-- A choice of stable labels along a nonempty expansion sequence. -/
private noncomputable def labelChain {r : Nat} (S : BM4.LabelSystem r)
    {A : Arr r} {choices : Nat → Nat}
    (hpos : ∀ t, 0 < (seq A choices t).len)
    {f₀ : Nat → S.Lab} (hf₀ : Stable S A f₀) :
    ∀ t, {g : Nat → S.Lab // Stable S (seq A choices t) g} :=
  Nat.rec (motive := fun t => {g : Nat → S.Lab // Stable S (seq A choices t) g})
    ⟨f₀, hf₀⟩ fun t g =>
      ⟨_, (descent S g.2 (hpos t) (choices t) (by
        simpa [seq] using hpos (t + 1))).choose_spec.1⟩

private theorem labelChain_height_lt {r : Nat} (S : BM4.LabelSystem r)
    {A : Arr r} {choices : Nat → Nat}
    (hpos : ∀ t, 0 < (seq A choices t).len)
    {f₀ : Nat → S.Lab} (hf₀ : Stable S A f₀) (t : Nat) :
    ht S (seq A choices (t + 1)) (labelChain S hpos hf₀ (t + 1)).1
      < ht S (seq A choices t) (labelChain S hpos hf₀ t).1 :=
  (descent S (labelChain S hpos hf₀ t).2 (hpos t) (choices t)
    (hpos (t + 1))).choose_spec.2

/-- Termination of every standard expansion sequence using only the well-founded order in a
BM4.LabelSystem. No ordinal-valued label construction is referenced. -/
theorem terminates_of_pureLabelSystem {r : Nat} (S : BM4.LabelSystem r)
    (hInit : InitialStairs S) {A : Arr r} (hA : Std r A) (choices : Nat → Nat) :
    ∃ T, (seq A choices T).len = 0 := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ t, 0 < (seq A choices t).len :=
    fun t => Nat.pos_of_ne_zero (hcon t)
  obtain ⟨f₀, hf₀⟩ := std_stable S hInit hA (hpos 0)
  have hdesc := labelChain_height_lt S hpos hf₀
  obtain ⟨β, ⟨t₀, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := S.Lab)).has_min
      (Set.range fun t =>
        ht S (seq A choices t) (labelChain S hpos hf₀ t).1)
      ⟨_, Set.mem_range_self 0⟩
  exact hmin _ (Set.mem_range_self (t₀ + 1)) (hdesc t₀)

end BMSWrapper.PureLabelTermination
