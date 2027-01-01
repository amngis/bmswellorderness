import BmsWrapper.BMS

namespace BMS.Examples

/-- A three-row concrete column, with zero outside rows 0..2. -/
def col (a b c : Nat) : BMS.Column
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => 0

/-- The example

    (0)(1,1,1)(2,1)(1,1,1)

padded to three rows. -/
def userMatrix : BMS.Array :=
  [ col 0 0 0
  , col 1 1 1
  , col 2 1 0
  , col 1 1 1
  ]

/-- BM4 expansion with parameter N = 1 should produce

    (0)(1,1,1)(2,1)(1,1)(2,2,1)(3,2).

-/
def userExpanded : BMS.Array :=
  BMS.expand 3 1 userMatrix

example : userExpanded.length = 6 := by
  native_decide

example : BMS.entry userExpanded 0 3 = 1 := by
  native_decide

example : BMS.entry userExpanded 1 3 = 1 := by
  native_decide

example : BMS.entry userExpanded 2 3 = 0 := by
  native_decide

example : BMS.entry userExpanded 0 4 = 2 := by
  native_decide

example : BMS.entry userExpanded 1 4 = 2 := by
  native_decide

example : BMS.entry userExpanded 2 4 = 1 := by
  native_decide

example : BMS.entry userExpanded 0 5 = 3 := by
  native_decide

example : BMS.entry userExpanded 1 5 = 2 := by
  native_decide

example : BMS.entry userExpanded 2 5 = 0 := by
  native_decide

end BMS.Examples
