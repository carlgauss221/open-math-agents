import Erdos1052Z11EightLargeHighElevenBinaryConstants

namespace OMA.Erdos1052Z11EightLargeManyNonseedsLowElevenConstants

open OMA.Erdos1052Z11EightLargeBinaryExponentConstants (eightLargeBinarySmallWeight)
open OMA.Erdos1052Z11EightLargeHighElevenBinaryConstants
  (eightLargeHighElevenLower eightLargeRankWeight)

set_option exponentiation.threshold 120000

def eightLargeManyNonseedsLowElevenBinaryCut (close : Bool) : Nat → Nat
  | 4 => if close then 101026 else 99934
  | 5 => if close then 110914 else 109718
  | _ => 0

def eightLargeElevenTailLog (close : Bool) : Nat :=
  if close then 29654 else 29335

theorem eight_large_low_eleven_many_nonseed_parameters (close : Bool) {j : Nat}
    (hj : j = 4 ∨ j = 5) :
    let M : Nat := 10 ^ (if close then 361 else 355)
    let L : Nat := 2047 * 10 ^ (if close then 555 else 549)
    let smallW := eightLargeBinarySmallWeight close
    let ell := eightLargeElevenTailLog close
    let eCap := eightLargeHighElevenLower close - 4
    let k := 6 - j
    let cut := eightLargeManyNonseedsLowElevenBinaryCut close j
    let w2 := eightLargeRankWeight close (j - 2)
    let w3 := eightLargeRankWeight close (j - 1)
    let w4 := eightLargeRankWeight close j
    let offset := 387 - j + smallW
    2046 * (10 ^ 194 * M) < L ∧
      2 ^ 12 * M < 2 ^ (smallW + 1) ∧
      (1 + 11 ^ eCap) / 122 < 2 ^ (ell + 1) ∧
      L ^ 16 ≤ 2 ^ cut ∧
      5006 ≤ cut ∧
      2 ^ (j - 2) * L ^ (32 - 2 ^ (5 - (j - 2))) < 2 ^ (w2 + 1) ∧
      2 ^ (j - 1) * L ^ (32 - 2 ^ (5 - (j - 1))) < 2 ^ (w3 + 1) ∧
      2 ^ j * L ^ (32 - 2 ^ (5 - j)) < 2 ^ (w4 + 1) ∧
      offset + w4 < cut ∧
      offset + w3 + (cut / 4 + 5) < cut ∧
      offset + w3 + ell < cut ∧
      offset + w2 + (cut / 2 + 9) < cut ∧
      offset + w2 + (cut / 4 + 5 + ell) < cut ∧
      5 * (M * L ^ (32 - 2 ^ (5 - k))) < 2 ^ (2 * (cut / 4)) ∧
      cut % 4 = 2 ∧
      cut - 4 ≤ (if close then 110910 else 109714) := by
  rcases hj with rfl | rfl <;> cases close <;> decide +kernel

#print axioms eight_large_low_eleven_many_nonseed_parameters

end OMA.Erdos1052Z11EightLargeManyNonseedsLowElevenConstants
