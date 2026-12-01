import Erdos1052Z11FarHeavySmallSeedAt2446Rows1
import Erdos1052Z11FarHeavySmallSeedAt2446Rows2
import Erdos1052Z11FarHeavySmallSeedAt2446Rows3
import Erdos1052Z11FarHeavySmallSeedAt2446Rows4
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarHeavySmallSeedAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 6000

private theorem heavy_rows_checked : heavyCheckRange 84 58 = true :=
  @heavy_check_range_append 84 26 32
    (@heavy_check_range_append 84 12 14 heavy_rows_1_checked heavy_rows_2_checked)
    (@heavy_check_range_append 110 16 16 heavy_rows_3_checked heavy_rows_4_checked)

/-- A candidate small seed supplier of a weight-84 far exterior fails the
raw seed divisibility test in each of the three indicated seed indices. -/
theorem far_heavy_small_seed_not_dvd_at_2446 {b base t q a j x k : ℕ} {F D : Finset ℕ}
    (hb : b ∈ partners) (hIdx : (base, t) ∈ farHeavySmallSeedIndices)
    (haLo : 84 ≤ a) (haHi : a ≤ 141) (hj : j ≤ 18)
    (hF : F ⊆ free b) (hFCard : F.card ≤ 2)
    (hqEq : q + 1 = 2 ^ a * 11 ^ j * ∏ f ∈ F, f) (hqHi : q ≤ 10 ^ 45) (hqMod : q % 3 = 1)
    (hk : k ≤ 18) (hD : D ⊆ free b) (hDCard : D.card ≤ 2)
    (hxEq : x + 1 = 2 * 11 ^ k * q * ∏ d ∈ D, d) (hxHi : x ≤ 10 ^ 45) (hxMod : x % 3 = 1)
    (hOrder : 4 * t ∣ x - 1) : ¬ x ∣ base ^ (2 * t) + 1 := by
  let B := 11 ^ j * ∏ f ∈ F, f
  let C := 11 ^ k * ∏ d ∈ D, d
  have hqForm : q + 1 = 2 ^ a * B := hqEq.trans (by dsimp only [B]; ac_rfl)
  have hxForm : x + 1 = 2 * q * C := hxEq.trans (by dsimp only [C]; ac_rfl)
  have hWeight : (2 : ℕ) ^ 84 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) haLo
  have hBPos : 0 < B := Nat.pos_of_ne_zero (fun hZero => by simp [hZero] at hqForm)
  have hqLower : (2 : ℕ) ^ 84 ≤ q + 1 :=
    (hWeight.trans (Nat.le_mul_of_pos_right _ hBPos)).trans hqForm.ge
  have hDoubleQ : (2 : ℕ) ^ 84 ≤ 2 * q := by
    have hTwo : (2 : ℕ) ≤ 2 ^ 84 := by decide +kernel
    omega
  have hWeightPos : 0 < (2 : ℕ) ^ 84 := by positivity
  have hBUpper : B ≤ (10 ^ 45 + 1) / 2 ^ 84 :=
    (Nat.le_div_iff_mul_le hWeightPos).mpr (calc
      B * 2 ^ 84 = 2 ^ 84 * B := Nat.mul_comm _ _
      _ ≤ 2 ^ a * B := Nat.mul_le_mul_right _ hWeight
      _ = q + 1 := hqForm.symm
      _ ≤ 10 ^ 45 + 1 := Nat.succ_le_succ hqHi)
  have hCUpper : C ≤ (10 ^ 45 + 1) / 2 ^ 84 :=
    (Nat.le_div_iff_mul_le hWeightPos).mpr (calc
      C * 2 ^ 84 = 2 ^ 84 * C := Nat.mul_comm _ _
      _ ≤ 2 * q * C := Nat.mul_le_mul_right _ hDoubleQ
      _ = x + 1 := hxForm.symm
      _ ≤ 10 ^ 45 + 1 := Nat.succ_le_succ hxHi)
  have hB : B ∈ heavyCofactors := heavy_cofactor_mem hj (far_two_free_multiplier_mem hb hF hFCard) hBUpper
  have hC : C ∈ heavyCofactors := heavy_cofactor_mem hk (far_two_free_multiplier_mem hb hD hDCard) hCUpper
  have ha : a ∈ List.range' 84 58 := List.mem_range'_1.mpr ⟨haLo, by omega⟩
  have hAt := List.all_eq_true.mp heavy_rows_checked a ha
  have hPairCheck := List.all_eq_true.mp hAt B hB
  have hqValue : 2 ^ a * B - 1 = q := by omega
  dsimp only at hPairCheck
  rw [hqValue, if_pos ⟨hqHi, hqMod⟩] at hPairCheck
  have hxValue : heavySmallValue q C = x := by unfold heavySmallValue; omega
  have hSupplier := supplier_cofactor_mem hC (hxValue.symm ▸ hxHi)
  have hxCheck := List.all_eq_true.mp hPairCheck C hSupplier
  rw [hxValue, farHeavySeedCheck, if_pos hxMod] at hxCheck
  have hSeed := List.all_eq_true.mp hxCheck (base, t) hIdx
  dsimp only at hSeed
  rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp hOrder)] at hSeed
  exact fun hDiv => (of_decide_eq_true hSeed) (Nat.dvd_iff_mod_eq_zero.mp hDiv)

#print axioms far_heavy_small_seed_not_dvd_at_2446

end OMA.Erdos1052Z11FarHeavySmallSeedAt2446
