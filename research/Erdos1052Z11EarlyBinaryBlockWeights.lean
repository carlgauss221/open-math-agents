import Erdos1052Z11SophieBlocksAt2657And2659
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Batteries.Tactic.OpenPrivate

/-! Eleven-adic successor bounds for the normalized binary blocks at 5314 and 5318. -/

namespace OMA.Erdos1052Z11EarlyBinaryBlockWeights

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11SophieBlocksAt2657And2659 (sophie_normalized_blocks_at_2657_and_2659)
open private minusBlock plusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option exponentiation.threshold 5400

/-- The minus block with its factor of five removed when present. -/
def earlyBinaryMinus (m : ℕ) : ℕ :=
  let a := sophieMinus (m / 2)
  if 5 ∣ a then a / 5 else a

/-- The plus block with its factor of five removed when present. -/
def earlyBinaryPlus (m : ℕ) : ℕ :=
  let b := sophiePlus (m / 2)
  if 5 ∣ b then b / 5 else b

/-- Both normalized binary blocks are composite and exceed the small exterior product bound. -/
theorem early_binary_blocks {m : ℕ} (hm : m = 5314 ∨ m = 5318) :
    (2 ^ m + 1) / 5 = earlyBinaryMinus m * earlyBinaryPlus m ∧
      10 ^ 630 < earlyBinaryMinus m ∧ 10 ^ 630 < earlyBinaryPlus m ∧
      ¬ (earlyBinaryMinus m).Prime ∧ ¬ (earlyBinaryPlus m).Prime := by
  have hi : m / 2 = 2657 ∨ m / 2 = 2659 := by omega
  have hmEven : 2 * (m / 2) = m := by omega
  have hMinus : earlyBinaryMinus m = minusBlock (m / 2) := by
    rcases hm with rfl | rfl <;> decide +kernel
  have hSize : (10 : ℕ) ^ 630 ≤ 10 ^ 799 := by decide +kernel
  obtain ⟨hProd, hPlus, hMin, hCompPlus, hCompMinus⟩ :=
    sophie_normalized_blocks_at_2657_and_2659 hi
  rw [hMinus]
  change (2 ^ m + 1) / 5 = minusBlock (m / 2) * plusBlock (m / 2) ∧ _
  refine ⟨?_, hSize.trans_lt hMin, hSize.trans_lt hPlus, hCompMinus, hCompPlus⟩
  simpa only [hmEven, Nat.mul_comm (plusBlock (m / 2))] using hProd.symm

/-- The weight of the core and three large binary factors for one through five small factors. -/
def earlyBinaryWeightCap : ℕ → ℕ
  | 1 => 848
  | 2 => 936
  | 3 => 978
  | 4 => 1021
  | 5 => 1065
  | _ => 0

private theorem single_factor_weight_lt {a p s k M : ℕ}
    (ha : a = p * s) (hs : s ≤ M) (hPos : 0 < a % 11 ^ k)
    (hGap : a % 11 ^ k + M < 11 ^ k) : padicValNat 11 (p + 1) < k := by
  by_contra! hWeight
  have hDvd : 11 ^ k ∣ p + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (11 : ℕ) ≠ 1) (Nat.succ_ne_zero p)).2 hWeight
  have hSumDvd : 11 ^ k ∣ a + s := by
    simpa only [ha, Nat.add_mul, Nat.one_mul] using dvd_mul_of_dvd_left hDvd s
  have hNoDvd : ¬ 11 ^ k ∣ a := fun h => hPos.ne' (Nat.dvd_iff_mod_eq_zero.mp h)
  have hRem := Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hSumDvd hNoDvd
  exact hGap.not_ge (hRem.trans (Nat.add_le_add_left ((Nat.mod_le s (11 ^ k)).trans hs) _))

private theorem two_factor_weights_le {b q r t u : ℕ} (hb : b = q * r * t)
    (hq : 0 < q) (hr : 0 < r) (ht : 0 < t) (hBound : 4 * b < 11 ^ (u + 1)) :
    padicValNat 11 (q + 1) + padicValNat 11 (r + 1) ≤ u := by
  have hDvd : (11 : ℕ) ^ (padicValNat 11 (q + 1) + padicValNat 11 (r + 1)) ∣ (q + 1) * (r + 1) := by
    rw [pow_add]
    exact Nat.mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd
  have hSize : (q + 1) * (r + 1) ≤ 4 * b := calc
    _ ≤ (2 * q) * (2 * r) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * (q * r) := by ring
    _ ≤ 4 * b := Nat.mul_le_mul_left 4 (hb ▸ Nat.le_mul_of_pos_right (q * r) ht)
  have hPower := (Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos r)) hDvd).trans_lt
    (hSize.trans_lt hBound)
  exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp hPower)

private theorem exact_pair_weights_le {b q r : ℕ} (hb : b = q * r)
    (hq : 10 ^ 45 < q) (hr : 10 ^ 45 < r) (hResidue : b % 11 ≠ 1)
    (hBound : b / 10 ^ 45 + 1 < 11 ^ 726) :
    padicValNat 11 (q + 1) + padicValNat 11 (r + 1) ≤ 725 := by
  have hIndividual (x y : ℕ) (hProduct : b = x * y) (hy : 10 ^ 45 < y) :
      padicValNat 11 (x + 1) ≤ 725 := by
    have hx : x ≤ b / 10 ^ 45 :=
      (Nat.le_div_iff_mul_le (by decide +kernel : 0 < (10 : ℕ) ^ 45)).mpr
        (hProduct ▸ Nat.mul_le_mul_left x hy.le)
    have hDvd : (11 : ℕ) ^ padicValNat 11 (x + 1) ∣ x + 1 := pow_padicValNat_dvd
    have hPower := (Nat.le_of_dvd (Nat.succ_pos x) hDvd).trans_lt
      ((Nat.succ_le_succ hx).trans_lt hBound)
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp hPower)
  have hMod (x : ℕ) (h : 11 ∣ x + 1) : x % 11 = 10 := by
    have hZero : (x + 1) % 11 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
    omega
  by_cases hqDvd : 11 ∣ q + 1
  · have hrNotDvd : ¬ 11 ∣ r + 1 := by
      intro hrDvd
      apply hResidue
      rw [hb, Nat.mul_mod, hMod q hqDvd, hMod r hrDvd]
    rw [padicValNat.eq_zero_of_not_dvd hrNotDvd, Nat.add_zero]
    exact hIndividual q r hb hr
  · rw [padicValNat.eq_zero_of_not_dvd hqDvd, Nat.zero_add]
    exact hIndividual r q (hb.trans (Nat.mul_comm q r)) hq

private theorem exact_pair_checks {m a b : ℕ} (hm : m = 5314 ∨ m = 5318)
    (hBlocks : (a = earlyBinaryMinus m ∧ b = earlyBinaryPlus m) ∨
      (a = earlyBinaryPlus m ∧ b = earlyBinaryMinus m)) :
    0 < a % 11 ^ 44 ∧ a % 11 ^ 44 + 10 ^ 45 < 11 ^ 44 ∧
      b % 11 ≠ 1 ∧ b / 10 ^ 45 + 1 < 11 ^ 726 := by
  rcases hm with rfl | rfl <;>
    rcases hBlocks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide +kernel

private theorem two_factor_checks {m l a b : ℕ} (hm : m = 5314 ∨ m = 5318)
    (hlLo : 2 ≤ l) (hlHi : l ≤ 5)
    (hBlocks : (a = earlyBinaryMinus m ∧ b = earlyBinaryPlus m) ∨
      (a = earlyBinaryPlus m ∧ b = earlyBinaryMinus m)) :
    ∃ k u : ℕ, 0 < a % 11 ^ k ∧ a % 11 ^ k + 10 ^ (45 * l) < 11 ^ k ∧
      4 * b < 11 ^ (u + 1) ∧ 80 + (k - 1) + u ≤ earlyBinaryWeightCap l := by
  rcases hm with rfl | rfl <;>
    rcases hBlocks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    interval_cases l
  · exact ⟨87, 767, by decide +kernel⟩
  · exact ⟨130, 767, by decide +kernel⟩
  · exact ⟨174, 767, by decide +kernel⟩
  · exact ⟨217, 767, by decide +kernel⟩
  · exact ⟨87, 768, by decide +kernel⟩
  · exact ⟨130, 768, by decide +kernel⟩
  · exact ⟨173, 768, by decide +kernel⟩
  · exact ⟨217, 768, by decide +kernel⟩
  · exact ⟨88, 769, by decide +kernel⟩
  · exact ⟨130, 769, by decide +kernel⟩
  · exact ⟨173, 769, by decide +kernel⟩
  · exact ⟨217, 769, by decide +kernel⟩
  · exact ⟨87, 768, by decide +kernel⟩
  · exact ⟨130, 768, by decide +kernel⟩
  · exact ⟨173, 768, by decide +kernel⟩
  · exact ⟨217, 768, by decide +kernel⟩

/-- A one-factor block and a two-factor block bound the three large binary successor weights. -/
theorem early_binary_block_weights_le {m l a b p q r s t : ℕ}
    (hm : m = 5314 ∨ m = 5318) (hlLo : 1 ≤ l) (hlHi : l ≤ 5)
    (hBlocks : (a = earlyBinaryMinus m ∧ b = earlyBinaryPlus m) ∨
      (a = earlyBinaryPlus m ∧ b = earlyBinaryMinus m))
    (ha : a = p * s) (hb : b = q * r * t) (hs : s ≤ 10 ^ (45 * l)) (ht : 0 < t)
    (htOne : l = 1 → t = 1) (hq : 10 ^ 45 < q) (hr : 10 ^ 45 < r) :
    80 + padicValNat 11 (p + 1) + padicValNat 11 (q + 1) + padicValNat 11 (r + 1) ≤
      earlyBinaryWeightCap l := by
  by_cases hl : l = 1
  · obtain ⟨hPos, hGap, hResidue, hSize⟩ := exact_pair_checks hm hBlocks
    have hp := single_factor_weight_lt ha (by simpa only [hl, Nat.mul_one] using hs) hPos hGap
    have hPair := exact_pair_weights_le (by simpa only [htOne hl, Nat.mul_one] using hb)
      hq hr hResidue hSize
    rw [hl, earlyBinaryWeightCap]
    omega
  · obtain ⟨k, u, hPos, hGap, hSize, hCap⟩ := two_factor_checks hm (by omega) hlHi hBlocks
    have hp := single_factor_weight_lt ha hs hPos hGap
    have hPair := two_factor_weights_le hb (Nat.zero_lt_of_lt hq) (Nat.zero_lt_of_lt hr) ht hSize
    omega

#print axioms early_binary_blocks
#print axioms early_binary_block_weights_le

end OMA.Erdos1052Z11EarlyBinaryBlockWeights
