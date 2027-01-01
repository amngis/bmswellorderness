import BmsWrapper.GradedForest
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Data.Prod.Lex
import Mathlib.SetTheory.Ordinal.Rank

namespace BMSWrapper

open Forest

/-- A wrapper is the outermost node of a nonempty forest. -/
def IsWrapper {α : Type} : Forest α → Forest α → Prop
  | Forest.cons _ _ Forest.nil, Forest.cons _ _ _ => True
  | _, _ => False

/-- An abstract wrapper-unfolding specification.

For a label a and a child forest children, Unfold a children U says that
unfolding the wrapper P_a(children) produces the finite forest U.  The
correctness condition for BM4 is that every top-level block of U is either

* a strict subforest of children, or
* a wrapper whose label is strictly lower than a.

This condition is left explicit in WrapperStep so that the BM4 translation
proof can discharge it without changing the generic wrapper theorem. -/
abbrev UnfoldSpec (α : Type) :=
  α → Forest α → Forest α → Prop

/-- A structural wrapper reduction step.

The first three constructors are contextual closure.  The last constructor
is wrapper unfolding according to an UnfoldSpec. -/
inductive WrapperStep {α : Type}
    (labelLt : α → α → Prop)
    (unfoldSpec : UnfoldSpec α) :
    Forest α → Forest α → Prop where
  | label (a b children tail) :
      labelLt b a →
      WrapperStep labelLt unfoldSpec
        (Forest.cons a children tail)
        (Forest.cons b children tail)
  | children (a children children' tail) :
      WrapperStep labelLt unfoldSpec children children' →
      WrapperStep labelLt unfoldSpec
        (Forest.cons a children tail)
        (Forest.cons a children' tail)
  | tail (a children tail tail') :
      WrapperStep labelLt unfoldSpec tail tail' →
      WrapperStep labelLt unfoldSpec
        (Forest.cons a children tail)
        (Forest.cons a children tail')
  | unfoldWrapper (a children U) :
      unfoldSpec a children U →
      WrapperStep labelLt unfoldSpec
        (Forest.cons a children Forest.nil)
        U

/-- A forest is locally well-founded when every wrapper unfolding is
strictly below its source in the recursive structural order.

This is the precise guard needed by the wrapper theorem.  It is not assumed
that every syntactic forest satisfies it; BM4's legality invariant must
prove that generated matrices do. -/
def StrictUnfold {α : Type}
    (labelLt : α → α → Prop)
    (unfoldSpec : UnfoldSpec α) : Prop :=
  ∀ a children U,
    unfoldSpec a children U →
    ∀ block, BlockMem block U →
      Subforest block children ∨
      ∃ b subChildren,
        block = Forest.cons b subChildren Forest.nil ∧
        Relation.TransGen labelLt b a ∧
        (subChildren = children ∨ Subforest subChildren children)

/-- The wrapper reduction relation is well-founded whenever labels are
well-founded and every unfolding satisfies the strict-unfold guard. -/
def WrapperWellFoundedTheorem (α : Type)
    (labelLt : α → α → Prop)
    (unfoldSpec : UnfoldSpec α) : Prop :=
  WellFounded labelLt →
  StrictUnfold labelLt unfoldSpec →
  WellFounded (WrapperStep labelLt unfoldSpec)

/-- Every structural wrapper step does not increase forest height. -/
theorem WrapperStep.height_le {α : Type}
    {labelLt : α → α → Prop}
    {unfoldSpec : UnfoldSpec α}
    (hguard : StrictUnfold labelLt unfoldSpec)
    {source target : Forest α}
    (hstep : WrapperStep labelLt unfoldSpec source target) :
    target.height ≤ source.height := by
  induction hstep with
  | label a b children tail hlt =>
      change max (children.height + 1) tail.height ≤
        max (children.height + 1) tail.height
      exact Nat.le_refl _
  | children a children children' tail hstep ih =>
      change max (children'.height + 1) tail.height ≤
        max (children.height + 1) tail.height
      exact Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_max_left _ _),
         Nat.le_max_right _ _⟩
  | tail a children tail tail' hstep ih =>
      change max (children.height + 1) tail'.height ≤
        max (children.height + 1) tail.height
      exact Nat.max_le.mpr
        ⟨Nat.le_max_left _ _,
         Nat.le_trans ih (Nat.le_max_right _ _)⟩
  | unfoldWrapper a children U hunf =>
      apply Forest.height_le_of_blocks
      intro block hmem
      have hg := hguard a children U hunf block hmem
      rcases hg with hsub | ⟨b, subChildren, rfl, hlt, hsubChildren⟩
      · have hheight := Subforest.height_le hsub
        simpa [Forest.height] using Nat.le_trans hheight (Nat.le_succ _)
      · have hsubHeight : subChildren.height ≤ children.height := by
          rcases hsubChildren with rfl | hs
          · exact Nat.le_refl _
          · exact Subforest.height_le hs
        have hheight : subChildren.height + 1 ≤ children.height + 1 :=
          Nat.succ_le_succ hsubHeight
        simpa [Forest.height] using hheight

private abbrev NodeMeasure := Nat ×ₗ Ordinal.{0}

/-- Flatten a forest into the multiset of all its wrapper nodes.  A node is
ranked by its own tree height and then by the ordinal rank of its label. -/
private def nodeMeasure {α : Type} (rank : α → Ordinal.{0}) :
    Forest α → Multiset NodeMeasure
  | Forest.nil => 0
  | Forest.cons a children tail =>
      ({toLex (children.height + 1, rank a)} : Multiset NodeMeasure) +
        nodeMeasure rank children + nodeMeasure rank tail

private lemma dm_add_left {α : Type*} [Preorder α] {M N C : Multiset α}
    (h : Multiset.IsDershowitzMannaLT M N) :
    Multiset.IsDershowitzMannaLT (C + M) (C + N) := by
  rcases h with ⟨X, Y, Z, hZ, hM, hN, hYZ⟩
  refine ⟨C + X, Y, Z, hZ, ?_, ?_, hYZ⟩
  · rw [hM, add_assoc]
  · rw [hN, add_assoc]

private lemma dm_add_right {α : Type*} [Preorder α] {M N C : Multiset α}
    (h : Multiset.IsDershowitzMannaLT M N) :
    Multiset.IsDershowitzMannaLT (M + C) (N + C) := by
  simpa only [add_comm] using dm_add_left (C := C) h

private lemma dm_single {α : Type*} [Preorder α] {a b : α} (h : a < b) :
    Multiset.IsDershowitzMannaLT ({a} : Multiset α) ({b} : Multiset α) := by
  refine ⟨0, {a}, {b}, by simp, by simp, by simp, ?_⟩
  simpa using h

private lemma nodeMeasure_height_le {α : Type} {rank : α → Ordinal.{0}}
    {F : Forest α} {x : NodeMeasure} (hx : x ∈ nodeMeasure rank F) :
    (ofLex x).1 ≤ F.height := by
  induction F with
  | nil => simp [nodeMeasure] at hx
  | cons a children tail ihChildren ihTail =>
      simp only [nodeMeasure, Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with (rfl | hxChildren) | hxTail
      · simp only [Forest.height]
        exact Nat.le_max_left _ _
      · have h := ihChildren hxChildren
        exact Nat.le_trans h
          (Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _))
      · have h := ihTail hxTail
        exact Nat.le_trans h (Nat.le_max_right _ _)

private lemma nodeMeasure_lt_root_of_strict_subforest
    {α : Type} {rank : α → Ordinal.{0}} {a : α}
    {children block : Forest α}
    (hsub : Subforest block children) :
    ∀ x ∈ nodeMeasure rank block,
      x < toLex (children.height + 1, rank a) := by
  intro x hx
  have hHeight := nodeMeasure_height_le hx
  have hBlock := Subforest.height_le hsub
  have hlt : (ofLex x).1 < children.height + 1 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hHeight hBlock) (Nat.lt_succ_self _)
  change toLex (ofLex x) < toLex (children.height + 1, rank a)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hlt

private lemma nodeMeasure_lt_root_of_lower_wrapper
    {α : Type} {labelLt : α → α → Prop}
    {rank : α → Ordinal.{0}}
    (hRank : ∀ {x y}, Relation.TransGen labelLt x y → rank x < rank y)
    {a b : α} {children subChildren : Forest α}
    (hLabel : Relation.TransGen labelLt b a)
    (hSub : subChildren = children ∨ Subforest subChildren children) :
    ∀ x ∈ nodeMeasure rank (Forest.cons b subChildren Forest.nil),
      x < toLex (children.height + 1, rank a) := by
  have hSubHeight : subChildren.height ≤ children.height := by
    rcases hSub with rfl | h
    · exact Nat.le_refl _
    · exact Subforest.height_le h
  have hRankBA : rank b < rank a := hRank hLabel
  intro x hx
  simp [nodeMeasure] at hx
  change toLex (ofLex x) < toLex (children.height + 1, rank a)
  rw [Prod.Lex.toLex_lt_toLex]
  rcases hx with hxHead | hxChildren
  · have hHeadHeight : (ofLex x).1 = subChildren.height + 1 := by
      rw [hxHead]
      rfl
    have hHeadRank : (ofLex x).2 = rank b := by
      rw [hxHead]
      rfl
    rw [hHeadHeight, hHeadRank]
    have hRootHeight : subChildren.height + 1 ≤ children.height + 1 :=
      Nat.succ_le_succ hSubHeight
    rcases Nat.lt_or_eq_of_le hRootHeight with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hRankBA⟩
  · have hHeight := nodeMeasure_height_le hxChildren
    have hlt : (ofLex x).1 < children.height + 1 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hHeight hSubHeight) (Nat.lt_succ_self _)
    exact Or.inl hlt

private lemma exists_blockMem_of_mem_nodeMeasure
    {α : Type} {rank : α → Ordinal.{0}} {U : Forest α} {x : NodeMeasure}
    (hx : x ∈ nodeMeasure rank U) :
    ∃ block, BlockMem block U ∧ x ∈ nodeMeasure rank block := by
  induction U with
  | nil => simp [nodeMeasure] at hx
  | cons a children tail ihChildren ihTail =>
      simp only [nodeMeasure, Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with (rfl | hxChildren) | hxTail
      · exact ⟨Forest.cons a children Forest.nil, BlockMem.head,
          by simp [nodeMeasure]⟩
      · exact ⟨Forest.cons a children Forest.nil, BlockMem.head,
          by simp [nodeMeasure, hxChildren]⟩
      · obtain ⟨block, hmem, hxBlock⟩ := ihTail hxTail
        exact ⟨block, BlockMem.tail hmem, hxBlock⟩

private lemma nodeMeasure_unfold_lt
    {α : Type} {labelLt : α → α → Prop}
    {unfoldSpec : UnfoldSpec α}
    {rank : α → Ordinal.{0}}
    (hRank : ∀ {x y}, Relation.TransGen labelLt x y → rank x < rank y)
    (hGuard : StrictUnfold labelLt unfoldSpec)
    {a : α} {children U : Forest α}
    (hunf : unfoldSpec a children U) :
    Multiset.IsDershowitzMannaLT
      (nodeMeasure rank U)
      (nodeMeasure rank (Forest.cons a children Forest.nil)) := by
  let root : NodeMeasure := toLex (children.height + 1, rank a)
  have hAll : ∀ x ∈ nodeMeasure rank U, x < root := by
    intro x hx
    obtain ⟨block, hmem, hxBlock⟩ := exists_blockMem_of_mem_nodeMeasure hx
    have hg := hGuard a children U hunf block hmem
    rcases hg with hsub | ⟨b, subChildren, hEq, hLabel, hSub⟩
    · exact nodeMeasure_lt_root_of_strict_subforest hsub x hxBlock
    · subst block
      exact nodeMeasure_lt_root_of_lower_wrapper hRank hLabel hSub x hxBlock
  refine ⟨0, nodeMeasure rank U,
    nodeMeasure rank (Forest.cons a children Forest.nil), ?_, ?_, ?_, ?_⟩
  · simp [nodeMeasure]
  · simp
  · simp
  · intro y hy
    refine ⟨root, ?_, hAll y hy⟩
    simp [root, nodeMeasure]

/-- Every wrapper step strictly decreases the multiset measure. -/
theorem wrapper_wellFounded
    (α : Type) (labelLt : α → α → Prop)
    (unfoldSpec : UnfoldSpec α)
    (hLabel : WellFounded labelLt)
    (hGuard : StrictUnfold labelLt unfoldSpec) :
    WellFounded (fun smaller larger =>
      WrapperStep labelLt unfoldSpec larger smaller) := by
  letI : IsWellFounded α labelLt := ⟨hLabel⟩
  let rank : α → Ordinal.{0} := IsWellFounded.rank labelLt
  have hRank : ∀ {x y}, Relation.TransGen labelLt x y → rank x < rank y := by
    intro x y h
    induction h with
    | single hxy => exact IsWellFounded.rank_lt_of_rel hxy
    | tail _ hxy ih => exact lt_trans ih (IsWellFounded.rank_lt_of_rel hxy)
  have hStep : ∀ {source target}, WrapperStep labelLt unfoldSpec source target →
      Multiset.IsDershowitzMannaLT (nodeMeasure rank target)
        (nodeMeasure rank source) := by
    intro source target hstep
    induction hstep with
    | label a b children tail hlt =>
        have hNode : toLex (children.height + 1, rank b) <
            toLex (children.height + 1, rank a) :=
          Prod.Lex.toLex_lt_toLex.mpr
            (Or.inr ⟨rfl, IsWellFounded.rank_lt_of_rel hlt⟩)
        have hCtx := dm_add_right
          (C := nodeMeasure rank children + nodeMeasure rank tail) (dm_single hNode)
        simpa [nodeMeasure, add_assoc, add_comm, add_left_comm] using hCtx
    | children a children children' tail hstep ih =>
        have hHeight : children'.height ≤ children.height :=
          WrapperStep.height_le hGuard hstep
        by_cases sameHeight : children'.height = children.height
        · have hCtx := dm_add_left
            (C := ({toLex (children'.height + 1, rank a)} :
              Multiset NodeMeasure)) ih
          have hTailCtx := dm_add_right (C := nodeMeasure rank tail) hCtx
          simpa [nodeMeasure, sameHeight, add_assoc, add_comm, add_left_comm] using hTailCtx
        · have hlt : children'.height < children.height :=
            Nat.lt_of_le_of_ne hHeight sameHeight
          have hNode : toLex (children'.height + 1, rank a) <
              toLex (children.height + 1, rank a) :=
            Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.succ_lt_succ hlt))
          have hRootCtx := dm_add_right
            (C := nodeMeasure rank children') (dm_single hNode)
          have hChildrenCtx := dm_add_left
            (C := ({toLex (children.height + 1, rank a)} :
              Multiset NodeMeasure)) ih
          have hCombined := hRootCtx.trans hChildrenCtx
          have hTailCtx := dm_add_right (C := nodeMeasure rank tail) hCombined
          simpa [nodeMeasure, add_assoc, add_comm, add_left_comm] using hTailCtx
    | tail a children tail tail' hstep ih =>
        have hCtx := dm_add_right
          (C := ({toLex (children.height + 1, rank a)} :
            Multiset NodeMeasure) + nodeMeasure rank children) ih
        simpa [nodeMeasure, add_assoc, add_comm, add_left_comm] using hCtx
    | unfoldWrapper a children U hunf =>
        exact nodeMeasure_unfold_lt hRank hGuard hunf
  have hMeasureWellFounded :
      WellFounded (InvImage (Multiset.IsDershowitzMannaLT)
        (nodeMeasure rank)) :=
    InvImage.wf (nodeMeasure rank)
      (Multiset.wellFounded_isDershowitzMannaLT (α := NodeMeasure))
  exact Subrelation.wf
    (fun {_ _} h => hStep h)
    hMeasureWellFounded

end BMSWrapper
