import Erdos1052Z11SingleExteriorGapData
import Erdos1052Z11ExteriorSeedBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleExteriorGap

open scoped BigOperators
open OMA.Erdos1052Z11SingleExteriorGapData (splitPoint gapHolds)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_le seedRatio_nonneg abundance_eq_of_balance)
open private W weight_one from Erdos1052Z11Without240283

private theorem one_add_inv_eq_div {x : ℚ} (hx : 0 < x) :
    1 + 1 / x = (x + 1) / x := by
  rw [add_div, div_self hx.ne']

/-- An integer gap certificate transfers to the two rational abundance inequalities. -/
theorem rational_gap_of_integer_check {A B : ℕ} (hB : 0 < B) (hg : gapHolds A B) :
    let k := splitPoint A B
    0 < k ∧ 2 < ((A : ℚ) / B) * W k ∧ seedRatio 382 78 * ((A : ℚ) / B) * W (k + 1) < 2 := by
  let k := splitPoint A B
  obtain ⟨hk, hLow, hHi⟩ : 0 < k ∧ 2 * B * k < A * (k + 1) ∧
      ((2 : ℕ) ^ 382 + 1) * (11 ^ 78 + 1) * A * (k + 2) <
        2 * 2 ^ 382 * 11 ^ 78 * B * (k + 1) := hg
  have hBQ : (0 : ℚ) < B := by exact_mod_cast hB
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  have hWeight {n : ℕ} (hn : 0 < n) : W n = ((n : ℚ) + 1) / n :=
    one_add_inv_eq_div (by exact_mod_cast hn)
  change 0 < k ∧ 2 < ((A : ℚ) / B) * W k ∧ seedRatio 382 78 * ((A : ℚ) / B) * W (k + 1) < 2
  refine ⟨hk, ?_, ?_⟩
  · have h : (2 : ℚ) * B * k < (A : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast hLow
    rw [hWeight hk, div_mul_div_comm, lt_div_iff₀ (mul_pos hBQ hkQ)]
    simpa only [mul_assoc] using h
  · have hSeed : seedRatio 382 78 =
        (((2 : ℚ) ^ 382 + 1) * ((11 : ℚ) ^ 78 + 1)) / ((2 : ℚ) ^ 382 * (11 : ℚ) ^ 78) := by
      unfold seedRatio
      rw [one_add_inv_eq_div (by positivity : 0 < (2 : ℚ) ^ 382),
        one_add_inv_eq_div (by positivity : 0 < (11 : ℚ) ^ 78), div_mul_div_comm]
    have h : ((2 : ℚ) ^ 382 + 1) * ((11 : ℚ) ^ 78 + 1) * (A : ℚ) * ((k : ℚ) + 2) <
        2 * (2 : ℚ) ^ 382 * (11 : ℚ) ^ 78 * (B : ℚ) * ((k : ℚ) + 1) := by
      exact_mod_cast hHi
    rw [hSeed, hWeight (Nat.succ_pos k), div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by positivity)]
    push_cast
    rw [show (k : ℚ) + 1 + 1 = (k : ℚ) + 2 by ring]
    simpa only [mul_assoc] using h

private theorem weight_antitone_of_pos {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : W b ≤ W a := by
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have habQ : (a : ℚ) ≤ b := by exact_mod_cast hab
  exact add_le_add_right (one_div_le_one_div_of_le haQ habQ) 1

/-- A gap between two consecutive exterior weights rules out a singleton exterior set. -/
theorem no_single_exterior_of_gap {m e m₀ e₀ k s : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hCore : C ⊆ P) (hm : m₀ ≤ m) (he : e₀ ≤ e) (hSingle : P \ C = {s}) (hK : 0 < k)
    (hLow : 2 < (∏ p ∈ C, W p) * W k)
    (hHi : seedRatio m₀ e₀ * (∏ p ∈ C, W p) * W (k + 1) < 2) : False := by
  have hs : s ∈ P \ C := hSingle.symm ▸ Finset.mem_singleton_self s
  have hsPos : 0 < s := (hP s (Finset.mem_sdiff.mp hs).1).1.pos
  have hWeightNonneg (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hCoreNonneg : 0 ≤ ∏ p ∈ C, W p := Finset.prod_nonneg fun p _ => hWeightNonneg p
  have hSeedOne : 1 ≤ seedRatio m e := by
    unfold seedRatio
    have hTwo : (1 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ m := le_add_of_nonneg_right (by positivity)
    have hEleven : (1 : ℚ) ≤ 1 + 1 / (11 : ℚ) ^ e := le_add_of_nonneg_right (by positivity)
    simpa only [one_mul] using mul_le_mul hTwo hEleven (show (0 : ℚ) ≤ 1 by decide)
      (zero_le_one.trans hTwo)
  have hBalance : seedRatio m e * (∏ p ∈ C, W p) * W s = 2 := by
    have h := abundance_eq_of_balance hP E
    rw [← Finset.prod_sdiff (f := W) hCore, hSingle, Finset.prod_singleton] at h
    calc
      _ = seedRatio m e * (W s * ∏ p ∈ C, W p) := by ring
      _ = 2 := h
  by_cases hSmall : s ≤ k
  · have hPrefix : (∏ p ∈ C, W p) ≤ seedRatio m e * ∏ p ∈ C, W p := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hSeedOne hCoreNonneg
    have hBound : (∏ p ∈ C, W p) * W k ≤ 2 := calc
      _ ≤ (∏ p ∈ C, W p) * W s :=
        mul_le_mul_of_nonneg_left (weight_antitone_of_pos hsPos hSmall) hCoreNonneg
      _ ≤ seedRatio m e * (∏ p ∈ C, W p) * W s :=
        mul_le_mul_of_nonneg_right hPrefix (hWeightNonneg s)
      _ = 2 := hBalance
    exact (not_lt_of_ge hBound) hLow
  · have hkSucc : 0 < k + 1 := hK.trans (Nat.lt_succ_self k)
    have hLarge : k + 1 ≤ s := Nat.succ_le_of_lt (lt_of_not_ge hSmall)
    have hBound : (2 : ℚ) ≤ seedRatio m₀ e₀ * (∏ p ∈ C, W p) * W (k + 1) := calc
      2 = seedRatio m e * (∏ p ∈ C, W p) * W s := hBalance.symm
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hCoreNonneg)
        (weight_antitone_of_pos hkSucc hLarge) (hWeightNonneg s)
        (mul_nonneg (seedRatio_nonneg _ _) hCoreNonneg)
    exact (not_lt_of_ge hBound) hHi

end OMA.Erdos1052Z11SingleExteriorGap
