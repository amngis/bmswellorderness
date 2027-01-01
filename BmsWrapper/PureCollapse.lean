namespace BMSWrapper

/-- Pure combinatorial terms for a finite-iteration collapse.

The constructor limit C is a formal symbol, not an ordinal. Its one-step
expansions are the finite iterates C^n bottom for every natural number n.
This is the syntactic counterpart of
psi(C(Omega)) = sup_n psi(C(... psi(C(bottom)) ...)). -/
inductive CollapseTerm (Base Ctx : Type) : Type where
  | atom : Base → CollapseTerm Base Ctx
  | ctx : Ctx → CollapseTerm Base Ctx → CollapseTerm Base Ctx
  | limit : Ctx → CollapseTerm Base Ctx

namespace CollapseTerm

/-- Apply the same context n times. -/
def ctxPow {Base Ctx : Type} (C : Ctx) :
    Nat → CollapseTerm Base Ctx → CollapseTerm Base Ctx
  | 0, t => t
  | n + 1, t => ctx C (ctxPow C n t)

/-- One forward rewrite step.

A base step acts on atoms, a step may be taken inside a context, and a limit
symbol unfolds to every finite iterate of its context on a chosen bottom atom. -/
inductive Step {Base Ctx : Type} (BaseStep : Base → Base → Prop) :
    CollapseTerm Base Ctx → CollapseTerm Base Ctx → Prop where
  | atom {a b} : BaseStep a b →
      Step BaseStep (atom a) (atom b)
  | ctx {C x y} : Step BaseStep x y →
      Step BaseStep (ctx C x) (ctx C y)
  | limit (C : Ctx) (bottom : Base) (n : Nat) :
      Step BaseStep (limit C) (ctxPow C n (atom bottom))

/-- The standard termination relation: its first argument is the target of a
forward rewrite step and its second argument is the source. -/
abbrev Terminates (Base Ctx : Type) (BaseStep : Base → Base → Prop) :
    CollapseTerm Base Ctx → CollapseTerm Base Ctx → Prop :=
  fun smaller larger => Step BaseStep larger smaller

/-- The same orientation convention for the base rewrite. -/
abbrev BaseTerminates {Base : Type} (BaseStep : Base → Base → Prop) :
    Base → Base → Prop :=
  fun smaller larger => BaseStep larger smaller

private theorem acc_atom {Base Ctx : Type} {BaseStep : Base → Base → Prop}
    (hBase : WellFounded (BaseTerminates BaseStep)) (a : Base) :
    Acc (Terminates Base Ctx BaseStep) (atom a) := by
  induction hBase.apply a with
  | intro a _ ih =>
      apply Acc.intro
      intro y hy
      cases hy with
      | atom hstep => exact ih _ hstep

private theorem acc_ctx {Base Ctx : Type} {BaseStep : Base → Base → Prop}
    {C : Ctx} {t : CollapseTerm Base Ctx}
    (ht : Acc (Terminates Base Ctx BaseStep) t) :
    Acc (Terminates Base Ctx BaseStep) (ctx C t) := by
  induction ht with
  | intro t _ ih =>
      apply Acc.intro
      intro y hy
      cases hy with
      | ctx hstep => exact ih _ hstep

private theorem acc_ctxPow {Base Ctx : Type} {BaseStep : Base → Base → Prop}
    {C : Ctx} {bottom : Base}
    (hbottom : Acc (Terminates Base Ctx BaseStep) (atom bottom)) :
    ∀ n, Acc (Terminates Base Ctx BaseStep)
      (ctxPow C n (atom bottom)) := by
  intro n
  induction n with
  | zero => exact hbottom
  | succ n ih => exact acc_ctx (C := C) ih

/-- Every finite collapse term is accessible whenever the base rewrite is
well-founded. The proof is structural on the finite term: the contextual case
lifts accessibility through ctx, and the limit case has as reducts only
finite iterates of an accessible bottom atom. -/
theorem acc_all {Base Ctx : Type} {BaseStep : Base → Base → Prop}
    (hBase : WellFounded (BaseTerminates BaseStep)) :
    ∀ t : CollapseTerm Base Ctx, Acc (Terminates Base Ctx BaseStep) t := by
  intro t
  induction t with
  | atom a => exact acc_atom hBase a
  | ctx C t ih => exact acc_ctx (C := C) ih
  | limit C =>
      apply Acc.intro
      intro y hy
      cases hy with
      | limit C' bottom n =>
          exact acc_ctxPow (BaseStep := BaseStep) (C := C)
            (bottom := bottom) (acc_atom hBase bottom) n

/-- Adjoining formal finite-iteration limits preserves well-foundedness. -/
theorem step_wellFounded {Base Ctx : Type} {BaseStep : Base → Base → Prop}
    (hBase : WellFounded (BaseTerminates BaseStep)) :
    WellFounded (Terminates Base Ctx BaseStep) := by
  exact ⟨acc_all hBase⟩

end CollapseTerm

/-- The graded hierarchy used for a finite number of formal class atoms.
At level zero we have the base terms; level n+1 consists of collapse terms whose
contexts are themselves indexed by level-n terms. This is the syntactic
counterpart of using Omega_0, Omega_1, ..., Omega_n rather than a single
uncountable symbol. -/
abbrev GradedLevel (Base : Type) : Nat → Type
  | 0 => Base
  | n + 1 => CollapseTerm (GradedLevel Base n) (GradedLevel Base n)

/-- Forward reduction at each graded collapse level. -/
def GradedStep {Base : Type} (BaseStep : Base → Base → Prop) :
    ∀ n, GradedLevel Base n → GradedLevel Base n → Prop
  | 0 => BaseStep
  | n + 1 => CollapseTerm.Step (GradedStep BaseStep n)

/-- Every finite graded hierarchy of collapse levels preserves well-foundedness. -/
theorem gradedStep_wellFounded {Base : Type} {BaseStep : Base → Base → Prop}
    (hBase : WellFounded (CollapseTerm.BaseTerminates BaseStep)) :
    ∀ n, WellFounded
      (fun smaller larger => GradedStep BaseStep n larger smaller)
  | 0 => hBase
  | n + 1 =>
      CollapseTerm.step_wellFounded (gradedStep_wellFounded hBase n)

end BMSWrapper
