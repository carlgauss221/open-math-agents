import Erdos1052Z11NearMinimumCandidateData
import Erdos1052Z11NearMinimumData
import Erdos1052Z11NearMinimumSupport
import Erdos1052Z11NearEightCandidates
import Mathlib.Data.Nat.GCD.BigOperators

namespace OMA.Erdos1052Z11NearMinimumCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumData (closeMinimumLimit close_minimum_limit_range)
open OMA.Erdos1052Z11NearMinimumSupport
  (excludedFactor availableFactors available_factors_subset_insert)
open OMA.Erdos1052Z11NearEightCandidates
  (nearEightFloor nearEightLimit nearEightCoreCandidates near_eight_core_cases)

set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

private theorem bare_floor_bound : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    nearEightFloor ≤ lowerThreshold (nearProducts b c) := by
  decide +kernel

private theorem available_coprime_data : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    1 < excludedFactor c ∧
      Nat.Coprime (excludedFactor c) 2 ∧ Nat.Coprime (excludedFactor c) 11 ∧
      ∀ d ∈ availableFactors b c, Nat.Coprime (excludedFactor c) d := by
  decide +kernel

private theorem excluded_not_dvd_of_shape {b c p a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c)
    (hShape : p + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    ¬ excludedFactor c ∣ p + 1 := by
  obtain ⟨hOne, hTwo, hEleven, hFactors⟩ := available_coprime_data b hb c hc
  have hProduct : Nat.Coprime (excludedFactor c) (∏ d ∈ F, d) :=
    Nat.coprime_prod_right_iff.mpr fun d hd => hFactors d (hF hd)
  have hCoprime : Nat.Coprime (excludedFactor c) (p + 1) := by
    rw [hShape]
    exact ((hTwo.pow_right a).mul_right (hEleven.pow_right j)).mul_right hProduct
  intro hDiv
  have hGcd := Nat.gcd_eq_left_iff_dvd.mpr hDiv
  exact (ne_of_gt hOne) (hGcd.symm.trans hCoprime)

private theorem minimum_candidates_eq {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    ((nearEightCoreCandidates b c 1).filter fun p =>
      lowerThreshold (nearProducts b c) < p ∧ p < closeMinimumLimit c ∧
        ¬ excludedFactor c ∣ p + 1) = nearMinimumCandidates b c := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

/-- The supported least prime in the close-prime window belongs to the finite list. -/
theorem near_minimum_candidate_cases {b c p a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hp : p.Prime)
    (hLo : lowerThreshold (nearProducts b c) < p) (hHi : p < closeMinimumLimit c)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 2) (ha : 1 ≤ a)
    (hShape : p + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    p ∈ nearMinimumCandidates b c := by
  have hFloor := (bare_floor_bound b hb c hc).trans_lt hLo
  have hMax := (close_minimum_limit_range hc).2.trans
    (by decide +kernel : 41 * 10 ^ 20 ≤ nearEightLimit 1)
  have hpEight := near_eight_core_cases (rank := 1) hb hc hp hFloor (hHi.trans_le hMax)
    (hF.trans (available_factors_subset_insert b c)) hCard ha hShape
  rw [← minimum_candidates_eq hb hc]
  exact Finset.mem_filter.mpr ⟨hpEight, hLo, hHi, excluded_not_dvd_of_shape hb hc hF hShape⟩

end OMA.Erdos1052Z11NearMinimumCandidates
