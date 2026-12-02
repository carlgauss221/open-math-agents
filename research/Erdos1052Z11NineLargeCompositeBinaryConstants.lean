import Erdos1052Z11CompositeElevenExponentConstantsAtTwenty

namespace OMA.Erdos1052Z11NineLargeCompositeBinaryConstants

open OMA.Erdos1052Z11CompositeElevenExponentConstantsAtTwenty
  (compositeElevenSmallExponent compositeElevenRankScale)

set_option exponentiation.threshold 220000

def nineLargeCompositeBinarySmallWeight (close : Bool) : Nat :=
  if close then 1040 else 990

def nineLargeCompositeBinaryRankWeight (close : Bool) : Nat → Nat
  | 1 => if close then 53961 else 52366
  | 2 => if close then 80942 else 78550
  | 3 => if close then 94433 else 91642
  | 4 => if close then 101179 else 98189
  | _ => 0

def nineLargeCompositeBinaryCut (close : Bool) (j : Nat) : Nat → Nat
  | 2 => if j = 4 then (if close then 127818 else 124030)
         else (if close then 109990 else 106698)
  | 3 => if close then 163950 else 159066
  | 4 => if close then 190930 else 185246
  | 5 => if close then 204418 else 198338
  | _ => 0

def nineLargeCompositeBinaryCap (close : Bool) : Nat → Nat
  | 3 => if close then 204414 else 198334
  | 4 => if close then 190926 else 185242
  | 5 => if close then 163946 else 159062
  | 6 => if close then 109986 else 106694
  | _ => 0

/-- The scale, weight bounds and binary cutoff satisfy the ranked
inequalities for each possible count of nonseeds and binary seed factors. -/
theorem nine_large_composite_binary_parameters (close : Bool) {j b : Nat}
    (hj : 1 ≤ j) (hb : 2 ≤ b) (hSum : j + b ≤ 6) :
    let M : Nat := 10 ^ compositeElevenSmallExponent close 9
    let L := compositeElevenRankScale close 9
    let small := nineLargeCompositeBinarySmallWeight close
    let cut := nineLargeCompositeBinaryCut close j b
    let full := nineLargeCompositeBinaryRankWeight close j
    let rest := nineLargeCompositeBinaryRankWeight close (j - 1)
    let off := 388 - j + small
    let k := b - 1
    4094 * (10 ^ 194 * M) < L ∧
      2 ^ 11 * M < 2 ^ (small + 1) ∧
      L ^ 32 ≤ 11 ^ 160058 ∧
      L ^ 32 ≤ 2 ^ cut ∧
      5006 ≤ cut ∧
      2 ^ j * L ^ (64 - 2 ^ (6 - j)) < 2 ^ (full + 1) ∧
      2 ^ (j - 1) * L ^ (64 - 2 ^ (6 - (j - 1))) < 2 ^ (rest + 1) ∧
      off + full < cut ∧
      off + rest + (cut / 4 + 6) ≤ cut ∧
      5 * (M * L ^ (64 - 2 ^ (6 - k))) < 2 ^ (2 * (cut / 4)) ∧
      cut % 4 = 2 := by
  have hjCases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  have hbCases : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases hjCases with rfl | rfl | rfl | rfl <;>
    rcases hbCases with rfl | rfl | rfl | rfl
  all_goals first | (exfalso; omega) | (cases close <;> decide +kernel)

/-- Maximizing the row cutoff minus four over the binary and nonseed
counts gives the cap for each count of large eleven factors. -/
theorem nine_large_composite_binary_cap_le (close : Bool) {j b s : Nat}
    (hj : 1 ≤ j) (hb : 2 ≤ b) (hs : 3 ≤ s) (hSum : b + s + j = 9) :
    nineLargeCompositeBinaryCut close j b - 4 ≤ nineLargeCompositeBinaryCap close s := by
  have hjCases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  have hbCases : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  have hS : s = 9 - (j + b) := by omega
  subst s
  rcases hjCases with rfl | rfl | rfl | rfl <;>
    rcases hbCases with rfl | rfl | rfl | rfl
  all_goals first | (exfalso; omega) | (cases close <;> decide +kernel)

#print axioms nine_large_composite_binary_parameters
#print axioms nine_large_composite_binary_cap_le

end OMA.Erdos1052Z11NineLargeCompositeBinaryConstants
