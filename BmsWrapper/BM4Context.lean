import BmsWrapper.BMS

namespace BMSWrapper.BM4Context

open BMS

/-- The columns of the bad part after applying copy number q. -/
def copyBlock (r : Nat) (A : Array) (m0 p c : Nat) (B : Array) (q : Nat) : Array :=
  (List.range B.length).map fun j =>
    fun k =>
      let D := B.getD j (fun _ => 0)
      let originalIndex := p + j
      let base := D k
      if k < m0 && (originalIndex = p || ancestorAt A r k p originalIndex) then
        base + q * (entry A k c - entry A k p)
      else
        base

/-- The fixed bad-part copy context: everything except the copy index q. -/
structure CopyContext where
  rows : Nat
  original : Array
  topParent : Nat
  badRoot : Nat
  lastColumn : Nat
  badPart : Array

/-- Apply the context at copy index q and append the resulting block. -/
def CopyContext.append (C : CopyContext) (q : Nat) (acc : Array) : Array :=
  acc ++ copyBlock C.rows C.original C.topParent C.badRoot C.lastColumn
    C.badPart q

/-- Append copies 0, 1, ..., n one by one. -/
def CopyContext.iterate (C : CopyContext) (n : Nat) (start : Array) : Array :=
  (List.range (n + 1)).foldl (fun acc q => C.append q acc) start

/-- The bad-part context determined by a nonempty array whose last column has a
parent. -/
def ofArray (r : Nat) (A : Array) (m0 p : Nat) : CopyContext :=
  let c := A.length - 1
  {
    rows := r
    original := A
    topParent := m0
    badRoot := p
    lastColumn := c
    badPart := (A.drop p).dropLast
  }

/-- Folding a finite list of copy indices produces exactly the concatenation of
the corresponding copy blocks. -/
theorem foldl_range_eq (C : CopyContext) (m : Nat) (start : Array) :
    (List.range m).foldl (fun acc q => C.append q acc) start =
      start ++ (List.range m).flatMap
        (fun q => copyBlock C.rows C.original C.topParent C.badRoot
          C.lastColumn C.badPart q) := by
  induction m generalizing start with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, List.flatMap_append]
      simp [CopyContext.append, List.append_assoc]

/-- Sequential context iteration is the same flatMap used by BMS.expand. -/
theorem iterate_eq_flatMap (C : CopyContext) (n : Nat) (start : Array) :
    C.iterate n start =
      start ++ (List.range (n + 1)).flatMap
        (fun q => copyBlock C.rows C.original C.topParent C.badRoot
          C.lastColumn C.badPart q) := by
  simpa [CopyContext.iterate] using foldl_range_eq C (n + 1) start

/-- For an array whose highest parent exists, BMS.expand is precisely the
iteration of its bad-part copy context. -/
theorem expand_eq_iterate (r n : Nat) (A : Array) (m0 p : Nat)
    (hhp : highestParent A r = some (m0, p))
    (hB : 0 < ((A.drop p).dropLast).length) :
    BMS.expand r n A =
      let C := ofArray r A m0 p
      C.iterate n (A.take p) := by
  cases A with
  | nil =>
      simp only [List.drop_nil, List.dropLast, List.length_nil] at hB
      omega
  | cons col cols =>
      simp only [BMS.expand, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [hhp]
      simp only
      have hdrop : ((col :: cols).drop p).dropLast ≠ [] := by
        intro h
        rw [h] at hB
        simp at hB
      simp only [List.isEmpty_iff, hdrop, ↓reduceIte]
      rw [show (ofArray r (col :: cols) m0 p).iterate n
            ((col :: cols).take p) =
          ((col :: cols).take p) ++
            (List.range (n + 1)).flatMap
              (fun q => copyBlock r (col :: cols) m0 p
                ((col :: cols).length - 1)
                ((col :: cols).drop p).dropLast q) from
        iterate_eq_flatMap (ofArray r (col :: cols) m0 p) n
          ((col :: cols).take p)]
      simp [copyBlock, List.flatMap, Bool.and_eq_true]

end BMSWrapper.BM4Context
