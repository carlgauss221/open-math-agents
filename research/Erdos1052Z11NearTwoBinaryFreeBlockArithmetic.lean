import Erdos1052Z11FarTwoBinaryTwoNonseedExclusionAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTwoBinaryFreeBlockArithmetic

open OMA.Erdos1052Z11SophieSourceBudget (block exteriorFloor)
open OMA.Erdos1052Z11FarTwoBinaryTwoNonseedExclusionAtTwenty
  (early_binary_free_block_weight_le_173)
open private small_block_weight from Erdos1052Z11SophieSourceBudget

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 5500

private theorem small_cofactor_row {m : ℕ} (hm : m = 5314 ∨ m = 5318) (negative : Bool) :
    let remainder := block m negative % 11 ^ 167
    0 < remainder ∧ remainder + 5000001 * 10 ^ 166 < 11 ^ 167 := by
  rcases hm with rfl | rfl <;> cases negative <;> decide +kernel

/-- Either a short cofactor bounds the successor power by 166, or the
tenth prime divides the other block and cancels from the product bound. -/
theorem near_two_binary_free_block_impossible {m q s a z D M : ℕ}
    (negative : Bool) (hm : m = 5314 ∨ m = 5318)
    (hD : D ≤ 10 ^ 192) (hProduct : M ≤ z * 10 ^ 414) (hz : z ≤ 5000001 * 10 ^ 31)
    (hs : s ≤ 10 ^ 180) (hBlock : block m negative = q * s) (ha : 11 ^ a ∣ q + 1)
    (hOther : ∃ t, exteriorFloor ≤ t ∧ block m negative * t < 2 * D * M * 11 ^ a)
    (hCases : s ≤ 5000001 * 10 ^ 166 ∨ block m negative * z < 2 * D * M * 11 ^ a) :
    False := by
  obtain ⟨hLarge, hWeight⟩ := early_binary_free_block_weight_le_173 negative hm hs hBlock ha
  rcases hCases with hSmall | hTenth
  · obtain ⟨hPos, hResidue⟩ := small_cofactor_row hm negative
    have hShort : a ≤ 166 := by
      have h := small_block_weight hBlock ha hPos ((Nat.add_le_add_left hSmall _).trans_lt hResidue)
      omega
    have hM : M ≤ 10 ^ 452 := hProduct.trans ((Nat.mul_le_mul_right _ hz).trans (by decide +kernel))
    obtain ⟨t, ht, hBound⟩ := hOther
    have hLower : (10 : ℕ) ^ 799 * exteriorFloor ≤ block m negative * t :=
      Nat.mul_le_mul hLarge.le ht
    have hUpper : 2 * D * M * 11 ^ a ≤ 2 * (10 : ℕ) ^ 192 * 10 ^ 452 * 11 ^ 166 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) hM)
        (Nat.pow_le_pow_right (by decide) hShort)
    exact (by decide +kernel : (2 : ℕ) * 10 ^ 192 * 10 ^ 452 * 11 ^ 166 ≤
      10 ^ 799 * exteriorFloor).not_gt ((hLower.trans_lt hBound).trans_le hUpper)
  · have hUpper : 2 * D * M * 11 ^ a ≤ (2 * (10 : ℕ) ^ 192 * 10 ^ 414 * 11 ^ 173) * z := calc
      _ ≤ 2 * (10 : ℕ) ^ 192 * (z * 10 ^ 414) * 11 ^ 173 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) hProduct)
          (Nat.pow_le_pow_right (by decide) hWeight)
      _ = _ := by ac_rfl
    have hSmallBlock : block m negative < 2 * (10 : ℕ) ^ 192 * 10 ^ 414 * 11 ^ 173 :=
      Nat.lt_of_mul_lt_mul_right (hTenth.trans_le hUpper)
    exact hLarge.not_ge (hSmallBlock.le.trans (by decide +kernel))

#print axioms near_two_binary_free_block_impossible

end OMA.Erdos1052Z11NearTwoBinaryFreeBlockArithmetic
