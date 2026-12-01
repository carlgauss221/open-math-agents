import Erdos1052Z11NearTwoNonseedElevenSupplyCases
import Erdos1052Z11NearBinarySuccessorResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearBinaryBlockCofactorObstruction

open private mod_eq_one_of_two_negative_factors from Erdos1052Z11NearTwoNonseedElevenSupplyCases
open OMA.Erdos1052Z11NearBinarySuccessorResidues
  (near_binary_successor_large_product_bound near_binary_successor_small_product_bound)

set_option exponentiation.threshold 3000

private theorem eleven_pow_dvd_of_successor_shape {x u a j : ℕ}
    (hShape : x + 1 = 2 * 11 ^ u * a) (hLe : j ≤ u) : (11 : ℕ) ^ j ∣ x + 1 := by
  rw [hShape]
  exact (pow_dvd_pow 11 hLe).trans ((dvd_mul_left _ 2).trans (dvd_mul_right _ a))

/-- A normalized block cannot itself be a factor with the prescribed successor. -/
theorem binary_block_no_singleton {C u a : ℕ}
    (hLo : (2 : ℕ) ^ 2500 ≤ C) (hResidue : ¬ (11 : ℕ) ^ 16 ∣ C + 1)
    (hCap : a ≤ 10 ^ 512) (hShape : C + 1 = 2 * 11 ^ u * a) : False := by
  have hWeight : u ≤ 15 := by
    by_contra! hHi
    exact hResidue (eleven_pow_dvd_of_successor_shape hShape (by omega))
  have hUpper : C + 1 ≤ 2 * (11 : ℕ) ^ 15 * 10 ^ 512 := by
    rw [hShape]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hWeight)) hCap
  exact (hUpper.trans_lt near_binary_successor_small_product_bound).not_ge (hLo.trans (Nat.le_succ C))

private theorem binary_block_no_pair_low_weight_left {C p q a b u v : ℕ}
    (hLo : (2 : ℕ) ^ 2500 ≤ C)
    (hClear : C % (11 : ℕ) ^ 440 + 2 * 11 ^ 15 * 10 ^ 256 < 11 ^ 440)
    (hp : 0 < p) (hb : 0 < b) (hWeight : u ≤ 15) (hCap : a * b ≤ 10 ^ 256)
    (hProd : p * q = C) (hpShape : p + 1 = 2 * 11 ^ u * a)
    (hqShape : q + 1 = 2 * 11 ^ v * b) : False := by
  have hHeavy : 440 ≤ v := by
    by_contra! hSmall
    have hUpper : (p + 1) * (q + 1) ≤ 4 * (11 : ℕ) ^ 454 * 10 ^ 256 := calc
      _ = 4 * 11 ^ (u + v) * (a * b) := by rw [hpShape, hqShape, pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega))) hCap
    have hProdLo : C ≤ (p + 1) * (q + 1) :=
      hProd ▸ (Nat.mul_le_mul (Nat.le_succ p) (Nat.le_succ q))
    exact (hUpper.trans_lt near_binary_successor_large_product_bound).not_ge (hLo.trans hProdLo)
  have hSmallA : a ≤ 10 ^ 256 := (Nat.le_mul_of_pos_right a hb).trans hCap
  have hpBound : p ≤ 2 * (11 : ℕ) ^ 15 * 10 ^ 256 := (Nat.le_succ p).trans (by
    change p + 1 ≤ 2 * (11 : ℕ) ^ 15 * 10 ^ 256
    rw [hpShape]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hWeight)) hSmallA)
  have hDvd : (11 : ℕ) ^ 440 ∣ C + p := by
    rw [← hProd, show p * q + p = p * (q + 1) by ring]
    exact (eleven_pow_dvd_of_successor_shape hqShape hHeavy).trans (dvd_mul_left _ p)
  let M : ℕ := 11 ^ 440
  have hPos : 0 < C % M + p := Nat.add_pos_right _ hp
  have hBelow : C % M + p < M :=
    (Nat.add_le_add_left hpBound (C % M)).trans_lt hClear
  have hMod : C % M + p ≡ 0 [MOD M] :=
    ((Nat.mod_modEq C M).add_right p).trans (Nat.modEq_zero_iff_dvd.mpr hDvd)
  have hRem := Nat.dvd_iff_mod_eq_zero.mp (Nat.modEq_zero_iff_dvd.mp hMod)
  rw [Nat.mod_eq_of_lt hBelow] at hRem
  exact hPos.ne' hRem

/-- A normalized block cannot split into two factors whose successor
cofactors have the specified small joint product. -/
theorem binary_block_no_pair_of_small_cofactors {C p q a b u v : ℕ}
    (hLo : (2 : ℕ) ^ 2500 ≤ C) (hResidue : ¬ (11 : ℕ) ^ 16 ∣ C - 1)
    (hClear : C % (11 : ℕ) ^ 440 + 2 * 11 ^ 15 * 10 ^ 256 < 11 ^ 440)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hCap : a * b ≤ 10 ^ 256)
    (hProd : p * q = C) (hpShape : p + 1 = 2 * 11 ^ u * a)
    (hqShape : q + 1 = 2 * 11 ^ v * b) : False := by
  have hOne : 1 ≤ C := (by decide +kernel : (1 : ℕ) ≤ 2 ^ 2500).trans hLo
  by_cases hu : u ≤ 15
  · exact binary_block_no_pair_low_weight_left hLo hClear hp hb hu hCap hProd hpShape hqShape
  by_cases hv : v ≤ 15
  · rw [Nat.mul_comm p q] at hProd
    rw [Nat.mul_comm a b] at hCap
    exact binary_block_no_pair_low_weight_left hLo hClear hq ha hv hCap hProd hqShape hpShape
  have hMod : C ≡ 1 [MOD (11 : ℕ) ^ 16] := hProd ▸ mod_eq_one_of_two_negative_factors
    (eleven_pow_dvd_of_successor_shape hpShape (by omega))
    (eleven_pow_dvd_of_successor_shape hqShape (by omega))
  have hAdd : (C - 1) + 1 ≡ 0 + 1 [MOD (11 : ℕ) ^ 16] := by
    rw [Nat.sub_add_cancel hOne, zero_add]
    exact hMod
  exact hResidue (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ hAdd))

#print axioms binary_block_no_singleton
#print axioms binary_block_no_pair_of_small_cofactors

end OMA.Erdos1052Z11NearBinaryBlockCofactorObstruction
