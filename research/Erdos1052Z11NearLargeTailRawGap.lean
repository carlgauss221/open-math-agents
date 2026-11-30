import Erdos1052Z11LargeTailAbundanceGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearLargeTailRawGap

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open private W weight_one from Erdos1052Z11Without240283
open private large_tail_abundance_factor_le_of_card from Erdos1052Z11LargeTailAbundanceGap

set_option exponentiation.threshold 1500 in
/-- The five large tail factors and two seed factors constrain the deficit of the prefix. -/
theorem core45_large_tail_raw_gap_tight {P D : Finset ℕ} {m e : ℕ}
    (hD : D ⊆ P) (hTail : (P \ D).card ≤ 5) (hFloor : ∀ p ∈ P \ D, 10 ^ 431 ≤ p)
    (hm : 5114 ≤ m) (he : 838 ≤ e) (hBal : seedRatio m e * ∏ p ∈ P, W p = 2) :
    2 - (∏ p ∈ D, W p) < 1 / (10 : ℚ) ^ 428 := by
  let L : ℕ := 10 ^ 431
  let R : ℚ := ∏ p ∈ D, W p
  let F : ℚ := seedRatio m e * ∏ p ∈ P \ D, W p
  have hL : 0 < L := Nat.pow_pos (by decide)
  have hmL : L ≤ 2 ^ m :=
    (show L ≤ 2 ^ 1432 by dsimp only [L]; decide +kernel).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have heL : L ≤ 11 ^ e :=
    (show L ≤ 11 ^ 414 by dsimp only [L]; decide +kernel).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hFUpper : F ≤ 1 + 127 / (L : ℚ) := by
    simpa only [show (2 : ℚ) ^ (2 + 5) - 1 = 127 by norm_num] using
      large_tail_abundance_factor_le_of_card hL hTail hFloor hmL heL
  have hTailOne : 1 ≤ ∏ p ∈ P \ D, W p :=
    Finset.one_le_prod fun p _ => weight_one p
  have hSeedOne : 1 ≤ seedRatio m e := by
    unfold seedRatio
    have hTwo : (1 : ℚ) ≤ 1 + 1 / 2 ^ m := le_add_of_nonneg_right (by positivity)
    have hEleven : (1 : ℚ) ≤ 1 + 1 / 11 ^ e := le_add_of_nonneg_right (by positivity)
    simpa only [one_mul] using mul_le_mul hTwo hEleven zero_le_one
      (zero_le_one.trans hTwo)
  have hFOne : 1 ≤ F := hSeedOne.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hTailOne (seedRatio_nonneg m e))
  have hRNonneg : 0 ≤ R :=
    Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)
  have hFR : F * R = 2 := by
    dsimp only [F, R]
    rw [mul_assoc, Finset.prod_sdiff hD, hBal]
  have hRLe : R ≤ 2 := by
    simpa only [one_mul, hFR] using mul_le_mul_of_nonneg_right hFOne hRNonneg
  calc
    2 - (∏ p ∈ D, W p) = (F - 1) * R := by
      change 2 - R = _
      rw [← hFR]
      ring
    _ ≤ (127 / (L : ℚ)) * R :=
      mul_le_mul_of_nonneg_right (by linarith only [hFUpper]) hRNonneg
    _ ≤ (127 / (L : ℚ)) * 2 := mul_le_mul_of_nonneg_left hRLe (by positivity)
    _ < _ := by norm_num [L]

set_option exponentiation.threshold 1500 in
/-- A coarser deficit bound for applications using short cutoffs. -/
theorem core45_large_tail_raw_gap {P D : Finset ℕ} {m e : ℕ}
    (hD : D ⊆ P) (hTail : (P \ D).card ≤ 5) (hFloor : ∀ p ∈ P \ D, 10 ^ 431 ≤ p)
    (hm : 5114 ≤ m) (he : 838 ≤ e) (hBal : seedRatio m e * ∏ p ∈ P, W p = 2) :
    2 - (∏ p ∈ D, W p) < 1 / (10 : ℚ) ^ 400 :=
  (core45_large_tail_raw_gap_tight hD hTail hFloor hm he hBal).trans (by decide +kernel)

#print axioms core45_large_tail_raw_gap_tight

end OMA.Erdos1052Z11NearLargeTailRawGap
