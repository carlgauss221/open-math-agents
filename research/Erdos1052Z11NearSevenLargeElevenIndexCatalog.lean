import Erdos1052Z11ElevenHalfIndex62317Tail
import Erdos1052Z11ElevenHalfDivisorsAbove1e11
import Erdos1052Z11ElevenHalfIndicesThrough20358
import Erdos1052Z11NearEighteenElevenHalfCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11NearEighteenElevenHalfCases (core45_near_eighteen_eleven_half_cases)
open OMA.Erdos1052Z11NearEighteenDenominatorModel (core45_near_eighteen_exponents_bounded)
open OMA.Erdos1052Z11ElevenHalfDivisorsAbove1e11
  (furtherElevenWitnessRows furtherElevenExcluded core45_eleven_half_not_mem_further_excluded)
open OMA.Erdos1052Z11ElevenHalfIndicesThrough20358
  (elevenHalvesThrough20358 eleven_halves_through_20358_eq)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 mem_elevenSurvivors61390 eleven_half_index_cases_in_extension
    eleven_survivor_counts_61390 additional_eleven_survivor_range)
open OMA.Erdos1052Z11ElevenHalfIndex62317Tail
  (elevenHalfTailSurvivors62317 eleven_half_index_cases_through_62317)
open private core45_eleven_half_index_mem_of_lt_38890 from Erdos1052Z11FiveLargeHalfIndexCases
open private legacy_eleven_range from Erdos1052Z11SixLargeElevenHalfIndexCounts

set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

/-- The old catalog, nine further small-divisor exclusions, and the disjoint
extension through 62317. -/
def nearSevenLargeElevenPrimeIndices : Finset ℕ :=
  (elevenSurvivors61390 \ furtherElevenExcluded) ∪ elevenHalfTailSurvivors62317.toFinset

private theorem eleven_half_index_in_legacy_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (htPrime : (n.factorization 11 / 2).Prime) (htHi : n.factorization 11 / 2 < 61390) :
    n.factorization 11 / 2 ∈ elevenSurvivors61390 := by
  apply mem_elevenSurvivors61390.mpr
  rcases (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2 with he | he | he
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  by_cases heOld : n.factorization 11 < 38890
  · exact Or.inr (Or.inr (Or.inl
      (core45_eleven_half_index_mem_of_lt_38890 h hS hm4 he4 hb hCore he heOld htPrime)))
  rcases eleven_half_index_cases_in_extension htPrime (by omega) htHi with htKeep | hWitness
  · exact Or.inr (Or.inr (Or.inr htKeep))
  · obtain ⟨d, hd, hdHi, hdDvd⟩ := hWitness
    rw [show 2 * (n.factorization 11 / 2) = n.factorization 11 by omega] at hdDvd
    exact False.elim ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans_le (by decide +kernel))).2 hdDvd)

/-- Every prime eleven half-index through 62317 obeying the 45-core balance
is in the extended catalog. -/
theorem core45_eleven_half_prime_mem_through_62317 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (htPrime : (n.factorization 11 / 2).Prime) (htHi : n.factorization 11 / 2 ≤ 62317) :
    n.factorization 11 / 2 ∈ nearSevenLargeElevenPrimeIndices := by
  by_cases htOld : n.factorization 11 / 2 < 61390
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨eleven_half_index_in_legacy_window h hS hm4 he4 hb hCore htPrime htOld,
        core45_eleven_half_not_mem_further_excluded h hS hm4 he4 hb hCore⟩)
  · rcases eleven_half_index_cases_through_62317 htPrime (by omega) htHi with htKeep | hWitness
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr htKeep)
    · obtain ⟨d, hd, hdHi, hdDvd⟩ := hWitness
      rw [show 2 * (n.factorization 11 / 2) = n.factorization 11 by omega] at hdDvd
      exact False.elim ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
        (hdHi.trans_le (by decide +kernel))).2 hdDvd)

/-- In the close profiles with seven large exteriors, the eleven half-index
is a listed prime or one of the three surviving products. -/
theorem core45_near_seven_large_eleven_index_cases {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    T.card ≤ 18 → G.card = 7 →
      (t.Prime ∧ t ∈ nearSevenLargeElevenPrimeIndices) ∨
      t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2 := by
  intro P T G t hCount hG
  rcases core45_near_eighteen_eleven_half_cases h hS hm4 he4 hb hCore hc hcD hCount hG with ht | ht
  · have he := (core45_near_eighteen_exponents_bounded h hS hm4 he4 hb hCore hc hcD hCount hG).2
    exact Or.inl ⟨ht, core45_eleven_half_prime_mem_through_62317 h hS hm4 he4 hb hCore ht (by omega)⟩
  · exact Or.inr ht

private theorem legacy_index_lt_61390 {t : ℕ} (ht : t ∈ elevenSurvivors61390) :
    t < 61390 := by
  rcases mem_elevenSurvivors61390.mp ht with rfl | rfl | ht | ht
  · decide
  · decide
  · exact (legacy_eleven_range ht).2.trans (by decide)
  · exact (additional_eleven_survivor_range ht).2

/-- The extended prime catalog has exactly 2635 entries. -/
theorem near_seven_large_eleven_prime_indices_card :
    nearSevenLargeElevenPrimeIndices.card = 2635 := by
  have hSubset : furtherElevenExcluded ⊆ elevenSurvivors61390 := by
    have hChecked : ((furtherElevenWitnessRows.map Prod.fst).all fun t =>
        decide (t ∈ elevenHalvesThrough20358)) = true := by decide +kernel
    have hSmall : furtherElevenExcluded ⊆ elevenHalvesThrough20358.toFinset := by
      intro t ht
      rw [furtherElevenExcluded, List.mem_toFinset] at ht
      exact List.mem_toFinset.mpr (of_decide_eq_true (List.all_eq_true.mp hChecked t ht))
    rw [eleven_halves_through_20358_eq] at hSmall
    exact hSmall.trans (Finset.filter_subset _ _)
  have hTailCheck : (elevenHalfTailSurvivors62317.all fun t => decide (61390 ≤ t)) = true := by
    decide +kernel
  have hDisjoint : Disjoint (elevenSurvivors61390 \ furtherElevenExcluded)
      elevenHalfTailSurvivors62317.toFinset := by
    refine Finset.disjoint_left.mpr fun t ht hTail => ?_
    exact (legacy_index_lt_61390 (Finset.mem_sdiff.mp ht).1).not_ge
      (of_decide_eq_true (List.all_eq_true.mp hTailCheck t (List.mem_toFinset.mp hTail)))
  have hTailCard : elevenHalfTailSurvivors62317.toFinset.card = 35 := by
    rw [List.toFinset_card_of_nodup (by decide +kernel)]
    decide +kernel
  have hExcludedCard : furtherElevenExcluded.card = 9 := by decide +kernel
  rw [nearSevenLargeElevenPrimeIndices, Finset.card_union_of_disjoint hDisjoint,
    Finset.card_sdiff_of_subset hSubset, eleven_survivor_counts_61390.1, hExcludedCard, hTailCard]

#print axioms core45_eleven_half_prime_mem_through_62317
#print axioms core45_near_seven_large_eleven_index_cases
#print axioms near_seven_large_eleven_prime_indices_card

end OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog
