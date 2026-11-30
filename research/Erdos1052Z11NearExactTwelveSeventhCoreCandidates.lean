import Erdos1052Z11NearExactTwelveSeventhCoreUpperChecks
import Erdos1052Z11NearExactTenSixthCandidateCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport
  (availableFactors available_factors_data available_factors_subset_insert excludedFactor)
open OMA.Erdos1052Z11NearExactTenSeedCore (coreUpper)
open OMA.Erdos1052Z11NearEightCandidates (nearEightCoreCandidates near_eight_core_cases)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreCandidates near_fifth_high_core_cases)
open OMA.Erdos1052Z11NearExactTenSixthCoreCandidates
  (nearExactTenSixthHighCoreCandidates near_exact_ten_sixth_high_core_cases)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCoreCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCoreCandidates
  (nearExactTwelveSixthHighCoreCandidates near_exact_twelve_sixth_high_core_cases)
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes
open private cofactor_card_le_two from Erdos1052Z11NearFifthSuccessorShapes

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private def earlierCoreCandidates (b c : ℕ) : Finset ℕ :=
  (nearExactTenSixthCoreCandidates b c ∪ nearExactTwelveSixthHighCoreCandidates b c).filter
    fun x => ¬ excludedFactor c ∣ x + 1

/-- Core-supported candidates for the seventh minimum up to its uniform cutoff. -/
def nearExactTwelveSeventhCoreCandidates (b c : ℕ) : Finset ℕ :=
  (earlierCoreCandidates b c ∪ (middleCoreList b c).toFinset) ∪ (upperCoreList b c).toFinset

private theorem excluded_factor_not_dvd_core_form {b c a j x : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    ¬ excludedFactor c ∣ x + 1 := by
  have hData : ∀ b ∈ partners, ∀ c ∈ closePrimes, excludedFactor c ≠ 1 ∧
      (excludedFactor c).Coprime 2 ∧ (excludedFactor c).Coprime 11 ∧
      ∀ d ∈ availableFactors b c, (excludedFactor c).Coprime d := by
    decide +kernel
  obtain ⟨hNotOne, hTwo, hEleven, hFactors⟩ := hData b hb c hc
  have hProd : ∀ T : Finset ℕ, (∀ d ∈ T, (excludedFactor c).Coprime d) →
      (excludedFactor c).Coprime (∏ d ∈ T, d) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert d T hd ih =>
      intro hAll
      rw [Finset.prod_insert hd]
      exact (hAll d (Finset.mem_insert_self _ _)).mul_right
        (ih fun f hf => hAll f (Finset.mem_insert_of_mem hf))
  have hCoprime := ((hTwo.pow_right a).mul_right (hEleven.pow_right j)).mul_right
    (hProd F fun d hd => hFactors d (hF hd))
  rw [hShape]
  exact fun hDvd => hNotOne (hCoprime.eq_one_of_dvd hDvd)

private theorem twice_core_product_le_successor {x a j d : ℕ}
    (ha : 1 ≤ a) (hShape : x + 1 = 2 ^ a * 11 ^ j * d) : 2 * d ≤ x + 1 := by
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  rw [hShape]
  exact Nat.mul_le_mul_right _ (hTwo.trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))

private theorem earlier_core_cases {b c x a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hxPrime : x.Prime)
    (hxLo : 41000000000000000000 < x) (hxHi : x < 481 * 10 ^ 26)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (ha : 1 ≤ a) (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    x ∈ earlierCoreCandidates b c := by
  refine Finset.mem_filter.mpr ⟨?_, excluded_factor_not_dvd_core_form hb hc hF hShape⟩
  have hProd : 1 ≤ ∏ d ∈ F, d := Finset.prod_pos fun d hd =>
    (by decide : 0 < (907039141 : ℕ)).trans_le ((available_factors_data hb hc).2.2.2.2 d (hF hd))
  have hPowBound {L : ℕ} (hL : x < L) :
      2 ^ a * 11 ^ j * (∏ d ∈ F, d) ≤ L := hShape ▸ (show x + 1 ≤ L from Nat.succ_le_of_lt hL)
  by_cases hFifth : x < 22 * 10 ^ 26
  · have hCardTwo := cofactor_card_le_two hb hc hF
      ((twice_core_product_le_successor ha hShape).trans (Nat.succ_le_of_lt hFifth))
    have hSmall : x ∈ nearEightCoreCandidates b c 4 ∪ nearFifthHighCoreCandidates b c := by
      by_cases hEight : x < 94 * 10 ^ 24
      · exact Finset.mem_union_left _
          (near_eight_core_cases hb hc hxPrime hxLo hEight
            (hF.trans (available_factors_subset_insert b c)) hCardTwo ha hShape)
      · obtain ⟨hA, hJ⟩ := bounded_successor_exponents (aMax := 90) (jMax := 25)
          ha hProd (hPowBound hFifth) (by decide +kernel) (by decide +kernel)
        exact Finset.mem_union_right _
          (near_fifth_high_core_cases hb hc hxPrime (not_lt.mp hEight) hFifth
            hF hCardTwo ha hA hJ hShape)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hSmall)
  · obtain ⟨hA, hJ⟩ := bounded_successor_exponents (aMax := 95) (jMax := 27)
      ha hProd (hPowBound hxHi) (by decide +kernel) (by decide +kernel)
    by_cases hOldSixth : x < 41 * 10 ^ 27
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (near_exact_ten_sixth_high_core_cases hb hc hxPrime (not_lt.mp hFifth) hOldSixth
          hF hCard ha hA hJ hShape))
    · exact Finset.mem_union_right _
        (near_exact_twelve_sixth_high_core_cases hb hc hxPrime (not_lt.mp hOldSixth) hxHi
          hF hCard ha hA hJ hShape)

/-- Every prime of the core-supported successor shape in the seventh window lies in the catalogue. -/
theorem near_exact_twelve_seventh_core_cases {b c x a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hxPrime : x.Prime)
    (hxLo : 41000000000000000000 < x) (hxHi : x < 851 * 10 ^ 27)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (ha : 1 ≤ a) (hA : a ≤ 99) (hJ : j ≤ 28)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    x ∈ nearExactTwelveSeventhCoreCandidates b c := by
  by_cases hSixth : x < 481 * 10 ^ 26
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (earlier_core_cases hb hc hxPrime hxLo hSixth hF hCard ha hShape))
  by_cases hMiddle : x < coreUpper
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.mpr (middle_core_cases hb hc hxPrime (not_lt.mp hSixth)
        hMiddle hF hCard ha hShape)))
  · have hd := upper_multiplier_mem hb hc hF hCard
      ((twice_core_product_le_successor ha hShape).trans (Nat.succ_le_of_lt hxHi))
    have hRow := upper_core_mem_of_shape hxPrime (not_lt.mp hMiddle) hxHi ha hA hJ hShape
    exact Finset.mem_union_right _
      (List.mem_toFinset.mpr (upper_core_list_mem hb hc hd hRow))

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
