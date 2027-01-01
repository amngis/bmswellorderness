import BmsWrapper.GradedForest
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Data.Prod.Lex

namespace BMSWrapper

open Forest

/-- A wrapper is the outermost node of a nonempty forest. -/
def IsWrapper {α : Type} : Forest α → Forest α → Prop
  | Forest.cons _ _ Forest.nil, Forest.cons _ _ _ => True
  | _, _ => False

/-- An abstract wrapper-unfolding specification. -/
abbrev UnfoldSpec (α : Type) :=
  α → Forest α → Forest α → Prop

/-- A structural wrapper reduction step.

The first three constructors are contextual closure. The last constructor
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

/-- The strict-unfold guard. Every top-level block produced by an unfolding is
either a strict subforest of the children, or a lower-labelled wrapper whose
children are equal to or strictly below the original children. -/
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

/-- A strict relation bundled with transitivity and well-foundedness. -/
private structure StrictWFOrder (α : Type) where
  lt : α → α → Prop
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  wf : WellFounded lt

/-- A wrapper for a label, carrying the strict partial order needed by
Dershowitz--Manna without constructing ordinal ranks. -/
private structure LabelOf {α : Type} (O : StrictWFOrder α) where
  val : α

private instance {α : Type} (O : StrictWFOrder α) : LT (LabelOf O) where
  lt x y := O.lt x.val y.val

private instance {α : Type} (O : StrictWFOrder α) : LE (LabelOf O) where
  le x y := x = y ∨ O.lt x.val y.val

private instance {α : Type} (O : StrictWFOrder α) : Preorder (LabelOf O) where
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (O.trans hxy hyz)
  lt_iff_le_not_ge x y := by
    constructor
    · intro hxy
      refine ⟨Or.inr hxy, ?_⟩
      rintro (hEq | hyx)
      · subst y
        exact O.wf.asymmetric x.val x.val hxy hxy
      · exact O.wf.asymmetric x.val y.val hxy hyx
    · rintro ⟨hxy | hxy, hnot⟩
      · subst y
        exact False.elim (hnot (Or.inl rfl))
      · change O.lt x.val y.val
        exact hxy

private instance {α : Type} (O : StrictWFOrder α) :
    WellFoundedLT (LabelOf O) where
  wf := InvImage.wf LabelOf.val O.wf

private abbrev NodeMeasure {α : Type} (O : StrictWFOrder α) :=
  Nat ×ₗ LabelOf O

/-- Flatten a forest into the multiset of all its wrapper nodes. A node is
ranked by its own tree height and then by its label in the strict partial
order O. -/
private def nodeMeasure {α : Type} (O : StrictWFOrder α) :
    Forest α → Multiset (NodeMeasure O)
  | Forest.nil => 0
  | Forest.cons a children tail =>
      ({toLex (children.height + 1, (⟨a⟩ : LabelOf O))} :
          Multiset (NodeMeasure O)) +
        nodeMeasure O children + nodeMeasure O tail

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

private lemma nodeMeasure_height_le {α : Type} {O : StrictWFOrder α}
    {F : Forest α} {x : NodeMeasure O} (hx : x ∈ nodeMeasure O F) :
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
    {α : Type} {O : StrictWFOrder α} {a : α}
    {children block : Forest α}
    (hsub : Subforest block children) :
    ∀ x ∈ nodeMeasure O block,
      x < toLex (children.height + 1, (⟨a⟩ : LabelOf O)) := by
  intro x hx
  have hHeight := nodeMeasure_height_le hx
  have hBlock := Subforest.height_le hsub
  have hlt : (ofLex x).1 < children.height + 1 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hHeight hBlock) (Nat.lt_succ_self _)
  change toLex (ofLex x) <
    toLex (children.height + 1, (⟨a⟩ : LabelOf O))
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hlt

private lemma nodeMeasure_lt_root_of_lower_wrapper
    {α : Type} {labelLt : α → α → Prop}
    {O : StrictWFOrder α}
    (hRank : ∀ {x y}, Relation.TransGen labelLt x y →
      (⟨x⟩ : LabelOf O) < (⟨y⟩ : LabelOf O))
    {a b : α} {children subChildren : Forest α}
    (hLabel : Relation.TransGen labelLt b a)
    (hSub : subChildren = children ∨ Subforest subChildren children) :
    ∀ x ∈ nodeMeasure O (Forest.cons b subChildren Forest.nil),
      x < toLex (children.height + 1, (⟨a⟩ : LabelOf O)) := by
  have hSubHeight : subChildren.height ≤ children.height := by
    rcases hSub with rfl | h
    · exact Nat.le_refl _
    · exact Subforest.height_le h
  have hRankBA : (⟨b⟩ : LabelOf O) < (⟨a⟩ : LabelOf O) := hRank hLabel
  intro x hx
  simp [nodeMeasure] at hx
  change toLex (ofLex x) <
    toLex (children.height + 1, (⟨a⟩ : LabelOf O))
  rw [Prod.Lex.toLex_lt_toLex]
  rcases hx with hxHead | hxChildren
  · have hHeadHeight : (ofLex x).1 = subChildren.height + 1 := by
      rw [hxHead]
      rfl
    have hHeadRank : (ofLex x).2 = (⟨b⟩ : LabelOf O) := by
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
    {α : Type} {O : StrictWFOrder α} {U : Forest α} {x : NodeMeasure O}
    (hx : x ∈ nodeMeasure O U) :
    ∃ block, BlockMem block U ∧ x ∈ nodeMeasure O block := by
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
    {O : StrictWFOrder α}
    (hRank : ∀ {x y}, Relation.TransGen labelLt x y →
      (⟨x⟩ : LabelOf O) < (⟨y⟩ : LabelOf O))
    (hGuard : StrictUnfold labelLt unfoldSpec)
    {a : α} {children U : Forest α}
    (hunf : unfoldSpec a children U) :
    Multiset.IsDershowitzMannaLT
      (nodeMeasure O U)
      (nodeMeasure O (Forest.cons a children Forest.nil)) := by
  let root : NodeMeasure O :=
    toLex (children.height + 1, (⟨a⟩ : LabelOf O))
  have hAll : ∀ x ∈ nodeMeasure O U, x < root := by
    intro x hx
    obtain ⟨block, hmem, hxBlock⟩ := exists_blockMem_of_mem_nodeMeasure hx
    have hg := hGuard a children U hunf block hmem
    rcases hg with hsub | ⟨b, subChildren, hEq, hLabel, hSub⟩
    · exact nodeMeasure_lt_root_of_strict_subforest hsub x hxBlock
    · subst block
      exact nodeMeasure_lt_root_of_lower_wrapper hRank hLabel hSub x hxBlock
  refine ⟨0, nodeMeasure O U,
    nodeMeasure O (Forest.cons a children Forest.nil), ?_, ?_, ?_, ?_⟩
  · simp [nodeMeasure]
  · simp
  · simp
  · intro y hy
    refine ⟨root, ?_, hAll y hy⟩
    simp [root, nodeMeasure]

/-- Every wrapper step strictly decreases the multiset measure. The labels are
compared directly by a well-founded strict relation; no ordinal rank is used. -/
theorem wrapper_wellFounded
    (α : Type) (labelLt : α → α → Prop)
    (unfoldSpec : UnfoldSpec α)
    (hLabel : WellFounded labelLt)
    (hGuard : StrictUnfold labelLt unfoldSpec) :
    WellFounded (fun smaller larger =>
      WrapperStep labelLt unfoldSpec larger smaller) := by
  let O : StrictWFOrder α := {
    lt := Relation.TransGen labelLt
    trans := fun hab hbc => Relation.TransGen.trans hab hbc
    wf := hLabel.transGen
  }
  have hRank : ∀ {x y}, Relation.TransGen labelLt x y →
      (⟨x⟩ : LabelOf O) < (⟨y⟩ : LabelOf O) := by
    intro x y h
    change O.lt x y
    exact h
  have hStep : ∀ {source target}, WrapperStep labelLt unfoldSpec source target →
      Multiset.IsDershowitzMannaLT (nodeMeasure O target)
        (nodeMeasure O source) := by
    intro source target hstep
    induction hstep with
    | label a b children tail hlt =>
        have hLabelLt : (⟨b⟩ : LabelOf O) < (⟨a⟩ : LabelOf O) := by
          change O.lt b a
          exact Relation.TransGen.single hlt
        have hNode : toLex (children.height + 1, (⟨b⟩ : LabelOf O)) <
            toLex (children.height + 1, (⟨a⟩ : LabelOf O)) :=
          Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hLabelLt⟩)
        have hCtx := dm_add_right
          (C := nodeMeasure O children + nodeMeasure O tail) (dm_single hNode)
        simpa [nodeMeasure, add_assoc, add_comm, add_left_comm] using hCtx
    | children a children children' tail hstep ih =>
        have hHeight : children'.height ≤ children.height :=
          WrapperStep.height_le hGuard hstep
        by_cases sameHeight : children'.height = children.height
        · have hCtx := dm_add_left
            (C := ({toLex (children'.height + 1, (⟨a⟩ : LabelOf O))} :
              Multiset (NodeMeasure O))) ih
          have hTailCtx := dm_add_right (C := nodeMeasure O tail) hCtx
          simpa [nodeMeasure, sameHeight, add_assoc, add_comm,
            add_left_comm] using hTailCtx
        · have hlt : children'.height < children.height :=
            Nat.lt_of_le_of_ne hHeight sameHeight
          have hNode : toLex (children'.height + 1, (⟨a⟩ : LabelOf O)) <
              toLex (children.height + 1, (⟨a⟩ : LabelOf O)) :=
            Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.succ_lt_succ hlt))
          have hRootCtx := dm_add_right
            (C := nodeMeasure O children') (dm_single hNode)
          have hChildrenCtx := dm_add_left
            (C := ({toLex (children.height + 1, (⟨a⟩ : LabelOf O))} :
              Multiset (NodeMeasure O))) ih
          have hCombined := hRootCtx.trans hChildrenCtx
          have hTailCtx := dm_add_right
            (C := nodeMeasure O tail) hCombined
          simpa [nodeMeasure, add_assoc, add_comm,
            add_left_comm] using hTailCtx
    | tail a children tail tail' hstep ih =>
        have hCtx := dm_add_right
          (C := ({toLex (children.height + 1, (⟨a⟩ : LabelOf O))} :
            Multiset (NodeMeasure O)) + nodeMeasure O children) ih
        simpa [nodeMeasure, add_assoc, add_comm, add_left_comm] using hCtx
    | unfoldWrapper a children U hunf =>
        exact nodeMeasure_unfold_lt hRank hGuard hunf
  have hMeasureWellFounded :
      WellFounded (InvImage (Multiset.IsDershowitzMannaLT)
        (nodeMeasure O)) :=
    InvImage.wf (nodeMeasure O)
      (Multiset.wellFounded_isDershowitzMannaLT (α := NodeMeasure O))
  exact Subrelation.wf
    (fun {_ _} h => hStep h)
    hMeasureWellFounded

end BMSWrapper
