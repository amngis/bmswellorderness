import BmsWrapper.GradedForest
import BmsWrapper.BMS

namespace BMSWrapper

/-- Encode one column as a unary tower in the graded forest hierarchy.

This is a concrete syntactic encoding of the coordinate function, not yet the
P1-ancestor-context translation needed for the wrapper decomposition theorem. -/
def columnCode : (r : Nat) → BMS.Column → Graded r
  | 0, _ => 0
  | r + 1, col =>
      Forest.cons (columnCode r col) Forest.nil Forest.nil

/-- Encode a list of columns as a sibling forest. -/
def encodeColumns (r : Nat) (A : List BMS.Column) : Forest (Graded r) :=
  match A with
  | [] => Forest.nil
  | col :: rest =>
      Forest.cons (columnCode r col) Forest.nil (encodeColumns r rest)

/-- Concrete syntactic translation of an array into the graded hierarchy. -/
def translate (r : Nat) (A : BMS.Array) : Graded (r + 1) :=
  encodeColumns r A

/-- Interface placeholder for the yet-unproved wrapper-decomposition predicate. -/
def WrapperDecomp (_r : Nat) (_A _B : BMS.Array) : Prop :=
  True

end BMSWrapper
