import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11NineTenLargeElevenExponentConstants

set_option exponentiation.threshold 920000

def nineTenLargeSmallExponent (close : Bool) (g : Nat) : Nat :=
  45 * (10 - g) + (if close then 271 else 250)

def nineTenLargeRankScale (close : Bool) (g : Nat) : Nat :=
  (2 ^ (g + 3) - 1) * 10 ^ (194 + nineTenLargeSmallExponent close g)

def nineTenLargeElevenCap (close : Bool) : Nat → Nat → Nat
  | 9, 1 => if close then 252822 else 242474
  | 9, 2 => if close then 379078 else 363570
  | 9, 3 => if close then 442210 else 424122
  | 9, 4 => if close then 473774 else 454394
  | 9, 5 => if close then 489554 else 469530
  | 9, 6 => if close then 497446 else 477098
  | 10, 1 => if close then 461342 else 440674
  | 10, 2 => if close then 691882 else 660890
  | 10, 3 => if close then 807154 else 770998
  | 10, 4 => if close then 864790 else 826050
  | 10, 5 => if close then 893606 else 853578
  | 10, 6 => if close then 908014 else 867342
  | 10, 7 => if close then 915218 else 874222
  | _, _ => 0

theorem nine_ten_large_eleven_parameters (close : Bool) {g j : Nat}
    (hg : g = 9 ∨ g = 10) (hjLo : 1 ≤ j) (hjHi : j ≤ g - 3) :
    let M : Nat := 10 ^ nineTenLargeSmallExponent close g
    let L := nineTenLargeRankScale close g
    let cap := nineTenLargeElevenCap close g j
    2 * (2 ^ (g + 2) - 1) * (10 ^ 194 * M) < L ∧
      cap % 4 = 2 ∧
      (11 : Nat) ^ cap ≤ 122 * M * L ^ (2 ^ (g + 1) - 2 ^ (g + 1 - j)) ∧
      122 * M * L ^ (2 ^ (g + 1) - 2 ^ (g + 1 - j)) < (11 : Nat) ^ (cap + 4) := by
  rcases hg with rfl | rfl
  · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> cases close <;> decide +kernel
  · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases close <;> decide +kernel

theorem nine_ten_large_eleven_cap_le (close : Bool) {g j : Nat}
    (hg : g = 9 ∨ g = 10) (hjLo : 1 ≤ j) (hjHi : j ≤ g - 3) :
    nineTenLargeElevenCap close g j ≤
      (if g = 9 then (if close then 497446 else 477098) else (if close then 915218 else 874222)) := by
  rcases hg with rfl | rfl
  · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> cases close <;> decide +kernel
  · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases close <;> decide +kernel

#print axioms nine_ten_large_eleven_parameters
#print axioms nine_ten_large_eleven_cap_le

end OMA.Erdos1052Z11NineTenLargeElevenExponentConstants
