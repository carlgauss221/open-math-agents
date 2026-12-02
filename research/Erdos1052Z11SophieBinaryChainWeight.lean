import Erdos1052Z11NestedSophieDivisibility
import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11SophieBinaryChainWeight

open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)

set_option Elab.async false

private theorem eight_mul_raw_sophie_le {u : ℕ} (hu : 9 ≤ u) (sign : Bool) :
    8 * (if sign then sophiePlus u else sophieMinus u) ≤ 9 * (2 : ℕ) ^ u := by
  let a := (u + 1) / 2
  have ha : a + 4 ≤ u := by dsimp only [a]; omega
  have hPowPos : 0 < (2 : ℕ) ^ a := Nat.pow_pos Nat.zero_lt_two
  have hTail : 8 + 8 * (2 : ℕ) ^ a ≤ 2 ^ u := calc
    _ ≤ 16 * (2 : ℕ) ^ a := by omega
    _ = 2 ^ (a + 4) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two ha
  have hPlus : 8 * sophiePlus u ≤ 9 * (2 : ℕ) ^ u := by
    change 8 * (2 ^ u + 1 + 2 ^ a) ≤ 9 * 2 ^ u
    omega
  cases sign
  · have hMinusLe : sophieMinus u ≤ sophiePlus u := by
      unfold sophieMinus sophiePlus
      exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
    exact (Nat.mul_le_mul_left 8 hMinusLe).trans hPlus
  · exact hPlus

/-- Two successive binary weights fit within the binary power after
retaining the companion factor of the supplying Sophie block. -/
theorem sophie_binary_chain_weight_product_le {u x c s t v w : ℕ}
    (hu : 9 ≤ u) (sign : Bool) (hx : 9 ≤ x) (ht : 3 ≤ t)
    (hRaw : x * c ≤ (if sign then sophiePlus u else sophieMinus u))
    (hxShape : 2 * s ≤ x + 1)
    (hsShape : (2 : ℕ) ^ v * t ≤ s + 1) (htShape : (2 : ℕ) ^ w ≤ t + 1) :
    (2 : ℕ) ^ (v + w) * c ≤ 2 ^ u := by
  have htPos : 0 < t := by omega
  have hChain : (2 : ℕ) ^ (v + w) * t ≤ (s + 1) * (t + 1) := calc
    _ = (2 ^ v * t) * 2 ^ w := by rw [pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul hsShape htShape
  have hWeight : 3 * (2 : ℕ) ^ (v + w) ≤ 4 * (s + 1) := by
    apply Nat.le_of_mul_le_mul_right _ htPos
    calc
      _ = 3 * ((2 : ℕ) ^ (v + w) * t) := by rw [Nat.mul_assoc]
      _ ≤ 3 * ((s + 1) * (t + 1)) := Nat.mul_le_mul_left 3 hChain
      _ = (s + 1) * (3 * (t + 1)) := by ac_rfl
      _ ≤ (s + 1) * (4 * t) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  have hBound : 3 * (2 : ℕ) ^ (v + w) ≤ 2 * (x + 3) :=
    hWeight.trans (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (9 : ℕ))
  calc
    _ = 3 * (3 * (2 : ℕ) ^ (v + w)) * c := by ring
    _ ≤ 3 * (2 * (x + 3)) * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left 3 hBound)
    _ = 6 * (x + 3) * c := by ring
    _ ≤ 8 * x * c := Nat.mul_le_mul_right c (by omega)
    _ = 8 * (x * c) := by rw [Nat.mul_assoc]
    _ ≤ 8 * (if sign then sophiePlus u else sophieMinus u) := Nat.mul_le_mul_left 8 hRaw
    _ ≤ _ := eight_mul_raw_sophie_le hu sign

#print axioms sophie_binary_chain_weight_product_le

end OMA.Erdos1052Z11SophieBinaryChainWeight
