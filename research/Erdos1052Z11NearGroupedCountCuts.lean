import Erdos1052Z11NearExactTenPrefixCuts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearGroupedCountCuts

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio seedRatio_le seedRatio_nonneg)
open OMA.Erdos1052Z11NearExactTenCountBalance (raw_products_lt_two_of_balance)
open OMA.Erdos1052Z11NearExactTenCountGap (near_count_cap_through_10_pow_37_at_twelve)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private W weight_one from Erdos1052Z11Without240283

/-- The minimum lies below the cutoff when the remaining weights satisfy the given product bound. -/
theorem cutoff_of_grouped_tail_abundance {m e k t L A N : ℕ} {P D : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hD : D ⊆ P) (hLeast : t ∈ P \ D ∧ ∀ x ∈ P \ D, t ≤ x)
    (_hL : 3 ≤ L) (hm : 414 ≤ m) (he : 78 ≤ e)
    (hW : (∏ x ∈ D, W x) = (A : ℚ) / N)
    (hCap : seedRatio 414 78 * ((A : ℚ) / N) * W L ^ k < 2)
    (hTail : (∀ y ∈ P \ D, L ≤ y) → (∏ y ∈ P \ D, W y) ≤ W L ^ k) : t < L := by
  by_contra! hNot
  have hFloor : ∀ y ∈ P \ D, L ≤ y := fun y hy => hNot.trans (hLeast.2 y hy)
  have hNonneg (y : ℕ) : 0 ≤ W y := zero_le_one.trans (weight_one y)
  have hPrefixNonneg : 0 ≤ ∏ y ∈ D, W y := Finset.prod_nonneg fun y _ => hNonneg y
  have hTailNonneg : 0 ≤ ∏ y ∈ P \ D, W y := Finset.prod_nonneg fun y _ => hNonneg y
  have hRatio := mul_le_mul_of_nonneg_right (seedRatio_le hm he) hPrefixNonneg
  have hUpper := mul_le_mul hRatio (hTail hFloor) hTailNonneg
    (mul_nonneg (seedRatio_nonneg _ _) hPrefixNonneg)
  have hAbundance := abundance_eq_of_balance hP E
  have hSplit : seedRatio m e * (∏ y ∈ D, W y) * (∏ y ∈ P \ D, W y) = 2 := by
    rw [mul_assoc, mul_comm (∏ y ∈ D, W y), Finset.prod_sdiff hD, hAbundance]
  rw [hSplit, hW] at hUpper
  exact hCap.not_ge hUpper

/-- The grouped cutoff applies to up to twelve weights and thresholds at most `10^37`. -/
theorem minimum_lt_grouped_count_cutoff_at_twelve {m e k x : ℕ} {R : ℕ × ℕ} {P D : Finset ℕ}
    (hP : ∀ y ∈ P, y.Prime ∧ y ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ y ∈ P, (y + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ y ∈ P, y)
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P) (hkPos : 0 < k) (hkUpper : k ≤ 12)
    (hx : x ∈ P \ D) (hxMin : ∀ y ∈ P \ D, x ≤ y)
    (hDen : 0 < R.2) (hW : (∏ y ∈ D, W y) = (R.1 : ℚ) / R.2)
    (hThreshold : lowerThreshold R ≤ 10 ^ 37)
    (hTail : (∀ y ∈ P \ D, remainingCountCutoff k R ≤ y) →
      (∏ y ∈ P \ D, W y) ≤ W (remainingCountCutoff k R) ^ k) :
    x < remainingCountCutoff k R := by
  have hGap := raw_products_lt_two_of_balance hP E hD hDen hW
  obtain ⟨hL, hCap⟩ := near_count_cap_through_10_pow_37_at_twelve hDen hGap hThreshold hkPos hkUpper
  exact cutoff_of_grouped_tail_abundance hP E hD ⟨hx, hxMin⟩ hL hm he hW hCap hTail

/-- The count-sensitive cutoff applies to every tail with the same weight bound. -/
theorem minimum_lt_grouped_count_cutoff {m e k x : ℕ} {R : ℕ × ℕ} {P D : Finset ℕ}
    (hP : ∀ y ∈ P, y.Prime ∧ y ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ y ∈ P, (y + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ y ∈ P, y)
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P) (hkPos : 0 < k) (hkUpper : k ≤ 10)
    (hx : x ∈ P \ D) (hxMin : ∀ y ∈ P \ D, x ≤ y)
    (hDen : 0 < R.2) (hW : (∏ y ∈ D, W y) = (R.1 : ℚ) / R.2)
    (hThreshold : lowerThreshold R ≤ 10 ^ 30)
    (hTail : (∀ y ∈ P \ D, remainingCountCutoff k R ≤ y) →
      (∏ y ∈ P \ D, W y) ≤ W (remainingCountCutoff k R) ^ k) :
    x < remainingCountCutoff k R :=
  minimum_lt_grouped_count_cutoff_at_twelve hP E hm he hD hkPos (hkUpper.trans (by decide))
    hx hxMin hDen hW (hThreshold.trans (by decide +kernel)) hTail

#print axioms cutoff_of_grouped_tail_abundance
#print axioms minimum_lt_grouped_count_cutoff_at_twelve
#print axioms minimum_lt_grouped_count_cutoff

end OMA.Erdos1052Z11NearGroupedCountCuts
