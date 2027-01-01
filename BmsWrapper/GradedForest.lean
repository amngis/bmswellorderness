namespace BMSWrapper

/-- A finite ordered forest whose nodes carry labels of type α.

The three-branch encoding is

    nil
    cons label children tail

which is read as P_label(children) + tail. -/
inductive Forest (α : Type) : Type where
  | nil : Forest α
  | cons : α → Forest α → Forest α → Forest α

/-- The graded label/object hierarchy.

Level 0 is the natural-number label sort.  At level n+1, objects are finite
forests labeled by objects from level n. -/
abbrev Graded : Nat → Type
  | 0 => Nat
  | n + 1 => Forest (Graded n)

@[simp] def Forest.isNil {α : Type} : Forest α → Bool
  | Forest.nil => true
  | Forest.cons _ _ _ => false

/-- Structural size of a finite forest. -/
@[simp] def Forest.size {α : Type} : Forest α → Nat
  | Forest.nil => 0
  | Forest.cons _ children tail =>
      1 + children.size + tail.size

/-- Nesting height of a forest.  A sibling tail does not add depth. -/
@[simp] def Forest.height {α : Type} : Forest α → Nat
  | Forest.nil => 0
  | Forest.cons _ children tail =>
      max (children.height + 1) tail.height

/-- A top-level block belongs to a forest.

A top-level block is encoded as a forest with an empty tail. -/
inductive BlockMem {α : Type} : Forest α → Forest α → Prop where
  | head {a children tail} :
      BlockMem (Forest.cons a children Forest.nil)
        (Forest.cons a children tail)
  | tail {a children tail block} :
      BlockMem block tail →
      BlockMem block (Forest.cons a children tail)

/-- Strict structural subforest relation. -/
inductive Subforest {α : Type} : Forest α → Forest α → Prop where
  | child {a children tail} :
      Subforest children (Forest.cons a children tail)
  | tail {a children tail} :
      Subforest tail (Forest.cons a children tail)
  | trans {x y z} :
      Subforest x y → Subforest y z → Subforest x z

/-- A proper subforest never has larger nesting height. -/
theorem Subforest.height_le {α : Type} {x y : Forest α}
    (h : Subforest x y) : x.height ≤ y.height := by
  induction h with
  | child =>
      simp [Forest.height]
      exact Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _)
  | tail =>
      simp [Forest.height]
      exact Nat.le_max_right _ _
  | trans _ _ ih₁ ih₂ =>
      exact Nat.le_trans ih₁ ih₂

/-- Every proper subforest has strictly smaller syntactic size. -/
theorem Subforest.size_lt {α : Type} {x y : Forest α}
    (h : Subforest x y) : x.size < y.size := by
  induction h with
  | child =>
      simp [Forest.size]
      omega
  | tail =>
      simp [Forest.size]
      omega
  | trans _ _ ih₁ ih₂ =>
      exact Nat.lt_trans ih₁ ih₂

/-- Every top-level block has height no larger than its containing forest. -/
theorem BlockMem.height_le {α : Type} {block forest : Forest α}
    (h : BlockMem block forest) : block.height ≤ forest.height := by
  induction h with
  | head =>
      simp [Forest.height]
      exact Nat.le_max_left _ _
  | tail _ ih =>
      exact Nat.le_trans ih (Nat.le_max_right _ _)

/-- If every top-level block has height at most n, so does the forest. -/
theorem Forest.height_le_of_blocks {α : Type} {forest : Forest α} {n : Nat}
    (h : ∀ block, BlockMem block forest → block.height ≤ n) :
    forest.height ≤ n := by
  induction forest with
  | nil => simp [Forest.height]
  | cons a children tail ihChildren ihTail =>
      have hhead : children.height + 1 ≤ n := by
        simpa [Forest.height] using
          h (Forest.cons a children Forest.nil) BlockMem.head
      have htailBlocks : ∀ block, BlockMem block tail → block.height ≤ n := by
        intro block hb
        exact h block (BlockMem.tail hb)
      have htail : tail.height ≤ n := ihTail htailBlocks
      change max (children.height + 1) tail.height ≤ n
      exact Nat.max_le.mpr ⟨hhead, htail⟩

/-- The structural subforest relation is well-founded.

Every proper subforest has strictly smaller syntactic size. -/
theorem Subforest.wellFounded (α : Type) :
    WellFounded (@Subforest α) := by
  exact Subrelation.wf
    (fun {_ _} h => Subforest.size_lt h)
    (InvImage.wf Forest.size Nat.lt_wfRel.wf)

end BMSWrapper
