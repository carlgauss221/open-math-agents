import Erdos1052Z11EightLargeBinaryExponentConstants

namespace OMA.Erdos1052Z11EightLargeHighElevenBinaryConstants

open OMA.Erdos1052Z11EightLargeBinaryExponentConstants (eightLargeBinarySmallWeight)

set_option exponentiation.threshold 120000

def eightLargeHighElevenLower (close : Bool) : Nat :=
  if close then 8578 else 8486

def eightLargeHighElevenBinaryCut (close : Bool) (j : Nat) : Nat → Nat
  | 2 =>
      match j with
      | 1 | 2 | 3 => if close then 61758 else 61078
      | 4 => if close then 71378 else 70606
      | 5 => if close then 76326 else 75502
      | _ => 0
  | 3 => if close then 91430 else 90434
  | 4 => if close then 106270 else 105114
  | 5 => if close then 113686 else 112450
  | _ => 0

def eightLargeHighElevenBinaryCap (close : Bool) (j b : Nat) : Nat :=
  eightLargeHighElevenBinaryCut close j b - 4

def eightLargeRankWeight (close : Bool) : Nat → Nat
  | 1 => if close then 29675 else 29356
  | 2 => if close then 44514 else 44035
  | 3 => if close then 51933 else 51375
  | 4 => if close then 55644 else 55046
  | 5 => if close then 57499 else 56881
  | _ => 0

private theorem scale_parameters (close : Bool) :
    let M : Nat := 10 ^ (if close then 361 else 355)
    let L : Nat := 2047 * 10 ^ (if close then 555 else 549)
    2046 * (10 ^ 194 * M) < L ∧
      2 ^ 12 * M < 2 ^ (eightLargeBinarySmallWeight close + 1) ∧
      L ^ 16 ≤ 11 ^ (eightLargeHighElevenLower close) := by
  cases close <;> decide +kernel

private theorem rank_weight_checked (close : Bool) {r : Nat} (hr : r ≤ 5) :
    let L : Nat := 2047 * 10 ^ (if close then 555 else 549)
    2 ^ r * L ^ (32 - 2 ^ (5 - r)) < 2 ^ (eightLargeRankWeight close r + 1) := by
  have hCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> cases close <;> decide +kernel

private theorem scale_le_at_minimum_cut (close : Bool) :
    let L : Nat := 2047 * 10 ^ (if close then 555 else 549)
    L ^ 16 ≤ 2 ^ (eightLargeHighElevenBinaryCut close 1 2) := by
  cases close <;> decide +kernel

private theorem seed_lt_at_first_cut (close : Bool) {b : Nat} (hbLo : 2 ≤ b) (hbHi : b ≤ 5) :
    let M : Nat := 10 ^ (if close then 361 else 355)
    let L : Nat := 2047 * 10 ^ (if close then 555 else 549)
    let k := b - 1
    5 * (M * L ^ (32 - 2 ^ (5 - k))) < 2 ^ (2 * (eightLargeHighElevenBinaryCut close 1 b / 4)) := by
  have hCases : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> cases close <;> decide +kernel

theorem eight_large_high_eleven_binary_parameters (close : Bool) {j b : Nat}
    (hjLo : 1 ≤ j) (hjHi : j ≤ 5) (hbLo : 2 ≤ b) (hbHi : b ≤ 5) :
    let M : Nat := 10 ^ (if close then 361 else 355)
    let L : Nat := 2047 * 10 ^ (if close then 555 else 549)
    let smallW := eightLargeBinarySmallWeight close
    let k := b - 1
    let cut := eightLargeHighElevenBinaryCut close j b
    let full := eightLargeRankWeight close j
    let rest := eightLargeRankWeight close (j - 1)
    let offset := 387 - j + smallW
    2046 * (10 ^ 194 * M) < L ∧
      2 ^ 12 * M < 2 ^ (smallW + 1) ∧
      L ^ 16 ≤ 11 ^ (eightLargeHighElevenLower close) ∧
      L ^ 16 ≤ 2 ^ cut ∧
      5006 ≤ cut ∧
      2 ^ j * L ^ (32 - 2 ^ (5 - j)) < 2 ^ (full + 1) ∧
      2 ^ (j - 1) * L ^ (32 - 2 ^ (5 - (j - 1))) < 2 ^ (rest + 1) ∧
      offset + full < cut ∧
      offset + rest + (cut / 4 + 6) ≤ cut ∧
      5 * (M * L ^ (32 - 2 ^ (5 - k))) < 2 ^ (2 * (cut / 4)) ∧
      cut % 4 = 2 := by
  have hCuts :
      let cut := eightLargeHighElevenBinaryCut close j b
      let offset := 387 - j + eightLargeBinarySmallWeight close
      eightLargeHighElevenBinaryCut close 1 2 ≤ cut ∧
        eightLargeHighElevenBinaryCut close 1 b ≤ cut ∧
        5006 ≤ cut ∧
        offset + eightLargeRankWeight close j < cut ∧
        offset + eightLargeRankWeight close (j - 1) + (cut / 4 + 6) ≤ cut ∧
        cut % 4 = 2 := by
    have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    have hb : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> cases close <;> decide +kernel
  obtain ⟨hMin, hFirst, hCutLo, hOffsetFull, hOffsetRest, hCutMod⟩ := hCuts
  obtain ⟨hScale, hSmall, hEleven⟩ := scale_parameters close
  have hScaleCut := Nat.le_trans (scale_le_at_minimum_cut close)
    (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hMin)
  have hFull := rank_weight_checked close hjHi
  have hRest := rank_weight_checked close (r := j - 1) (by omega)
  have hExponent : 2 * (eightLargeHighElevenBinaryCut close 1 b / 4) ≤
      2 * (eightLargeHighElevenBinaryCut close j b / 4) := by omega
  have hSeed := Nat.lt_of_lt_of_le (seed_lt_at_first_cut close hbLo hbHi)
    (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hExponent)
  exact ⟨hScale, hSmall, hEleven, hScaleCut, hCutLo, hFull, hRest, hOffsetFull, hOffsetRest,
    hSeed, hCutMod⟩

theorem eight_large_high_eleven_binary_cap_le (close : Bool) {j b : Nat}
    (hjLo : 1 ≤ j) (hjHi : j ≤ 5) (hbLo : 2 ≤ b) (hbHi : b ≤ 5) :
    eightLargeHighElevenBinaryCap close j b ≤ (if close then 113682 else 112446) := by
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  have hb : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> cases close <;> decide +kernel

#print axioms eight_large_high_eleven_binary_parameters
#print axioms eight_large_high_eleven_binary_cap_le

end OMA.Erdos1052Z11EightLargeHighElevenBinaryConstants
