import Erdos1052Z11NineSingleElevenRemainingHalfIndices
import Erdos1052Z11NineTwoNonseedRelativeBinaryCheck

namespace OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryRows

open OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndices (remainingSingleElevenRowsHigh)
open OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryCheck (relativeBinaryGapCheck)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 500000

private def highRowPass (row : Nat × Nat) : Bool := relativeBinaryGapCheck row.1 row.2

private theorem high_checked_of_split {rows : List (Nat × Nat)} {count : Nat}
    (hFirst : (rows.take count).all highRowPass = true)
    (hLast : (rows.drop count).all highRowPass = true) :
    rows.all highRowPass = true := calc
  _ = (rows.take count ++ rows.drop count).all highRowPass :=
    congrArg (fun block : List (Nat × Nat) => block.all highRowPass) (List.take_append_drop count rows).symm
  _ = ((rows.take count).all highRowPass && (rows.drop count).all highRowPass) := List.all_append
  _ = true := Bool.and_eq_true_iff.mpr ⟨hFirst, hLast⟩

private theorem high_checked_000_016 : ((((remainingSingleElevenRowsHigh).take 112).take 48).take 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_016_032 : (((((remainingSingleElevenRowsHigh).take 112).take 48).drop 16).take 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_032_048 : (((((remainingSingleElevenRowsHigh).take 112).take 48).drop 16).drop 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_016_048 : ((((remainingSingleElevenRowsHigh).take 112).take 48).drop 16).all highRowPass = true :=
  high_checked_of_split (rows := (((remainingSingleElevenRowsHigh).take 112).take 48).drop 16) (count := 16)
    high_checked_016_032 high_checked_032_048

private theorem high_checked_000_048 : (((remainingSingleElevenRowsHigh).take 112).take 48).all highRowPass = true :=
  high_checked_of_split (rows := ((remainingSingleElevenRowsHigh).take 112).take 48) (count := 16)
    high_checked_000_016 high_checked_016_048

private theorem high_checked_048_064 : (((((remainingSingleElevenRowsHigh).take 112).drop 48).take 32).take 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_064_080 : (((((remainingSingleElevenRowsHigh).take 112).drop 48).take 32).drop 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_048_080 : ((((remainingSingleElevenRowsHigh).take 112).drop 48).take 32).all highRowPass = true :=
  high_checked_of_split (rows := (((remainingSingleElevenRowsHigh).take 112).drop 48).take 32) (count := 16)
    high_checked_048_064 high_checked_064_080

private theorem high_checked_080_096 : (((((remainingSingleElevenRowsHigh).take 112).drop 48).drop 32).take 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_096_112 : (((((remainingSingleElevenRowsHigh).take 112).drop 48).drop 32).drop 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_080_112 : ((((remainingSingleElevenRowsHigh).take 112).drop 48).drop 32).all highRowPass = true :=
  high_checked_of_split (rows := (((remainingSingleElevenRowsHigh).take 112).drop 48).drop 32) (count := 16)
    high_checked_080_096 high_checked_096_112

private theorem high_checked_048_112 : (((remainingSingleElevenRowsHigh).take 112).drop 48).all highRowPass = true :=
  high_checked_of_split (rows := ((remainingSingleElevenRowsHigh).take 112).drop 48) (count := 32)
    high_checked_048_080 high_checked_080_112

private theorem high_checked_000_112 : ((remainingSingleElevenRowsHigh).take 112).all highRowPass = true :=
  high_checked_of_split (rows := (remainingSingleElevenRowsHigh).take 112) (count := 48)
    high_checked_000_048 high_checked_048_112

private theorem high_checked_112_128 : ((((remainingSingleElevenRowsHigh).drop 112).take 48).take 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_128_144 : (((((remainingSingleElevenRowsHigh).drop 112).take 48).drop 16).take 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_144_160 : (((((remainingSingleElevenRowsHigh).drop 112).take 48).drop 16).drop 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_128_160 : ((((remainingSingleElevenRowsHigh).drop 112).take 48).drop 16).all highRowPass = true :=
  high_checked_of_split (rows := (((remainingSingleElevenRowsHigh).drop 112).take 48).drop 16) (count := 16)
    high_checked_128_144 high_checked_144_160

private theorem high_checked_112_160 : (((remainingSingleElevenRowsHigh).drop 112).take 48).all highRowPass = true :=
  high_checked_of_split (rows := ((remainingSingleElevenRowsHigh).drop 112).take 48) (count := 16)
    high_checked_112_128 high_checked_128_160

private theorem high_checked_160_176 : (((((remainingSingleElevenRowsHigh).drop 112).drop 48).take 32).take 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_176_192 : (((((remainingSingleElevenRowsHigh).drop 112).drop 48).take 32).drop 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_160_192 : ((((remainingSingleElevenRowsHigh).drop 112).drop 48).take 32).all highRowPass = true :=
  high_checked_of_split (rows := (((remainingSingleElevenRowsHigh).drop 112).drop 48).take 32) (count := 16)
    high_checked_160_176 high_checked_176_192

private theorem high_checked_192_208 : (((((remainingSingleElevenRowsHigh).drop 112).drop 48).drop 32).take 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_208_224 : ((((((remainingSingleElevenRowsHigh).drop 112).drop 48).drop 32).drop 16).take 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_224_236 : ((((((remainingSingleElevenRowsHigh).drop 112).drop 48).drop 32).drop 16).drop 16).all highRowPass = true := by
  decide +kernel

private theorem high_checked_208_236 : (((((remainingSingleElevenRowsHigh).drop 112).drop 48).drop 32).drop 16).all highRowPass = true :=
  high_checked_of_split (rows := ((((remainingSingleElevenRowsHigh).drop 112).drop 48).drop 32).drop 16) (count := 16)
    high_checked_208_224 high_checked_224_236

private theorem high_checked_192_236 : ((((remainingSingleElevenRowsHigh).drop 112).drop 48).drop 32).all highRowPass = true :=
  high_checked_of_split (rows := (((remainingSingleElevenRowsHigh).drop 112).drop 48).drop 32) (count := 16)
    high_checked_192_208 high_checked_208_236

private theorem high_checked_160_236 : (((remainingSingleElevenRowsHigh).drop 112).drop 48).all highRowPass = true :=
  high_checked_of_split (rows := ((remainingSingleElevenRowsHigh).drop 112).drop 48) (count := 32)
    high_checked_160_192 high_checked_192_236

private theorem high_checked_112_236 : ((remainingSingleElevenRowsHigh).drop 112).all highRowPass = true :=
  high_checked_of_split (rows := (remainingSingleElevenRowsHigh).drop 112) (count := 48)
    high_checked_112_160 high_checked_160_236

private theorem high_checked_000_236 : (remainingSingleElevenRowsHigh).all highRowPass = true :=
  high_checked_of_split (rows := remainingSingleElevenRowsHigh) (count := 112)
    high_checked_000_112 high_checked_112_236

/-- The high catalog rows satisfy the relative binary gap bound. -/
theorem relative_binary_gap_high {t B : Nat} (h : (t, B) ∈ remainingSingleElevenRowsHigh) :
    relativeBinaryGapCheck t B = true :=
  List.all_eq_true.mp high_checked_000_236 (t, B) h

#print axioms relative_binary_gap_high

end OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryRows
