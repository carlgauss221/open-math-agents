import Erdos1052Z11FarShortElevenRefinement
import Erdos1052Z11ShortDivisorOfCompositeEleven
import Erdos1052Z11SmallElevenDivisorsBelow2362
import Erdos1052Z11SmallElevenDivisorsBelow2764

namespace OMA.Erdos1052Z11FarMiddleElevenCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369
  (elevenHalfPrimesBelow15369 core45_eleven_half_prime_mem_below_15369)
open OMA.Erdos1052Z11FarShortElevenComposite (farShortElevenRefinedHalves)
open OMA.Erdos1052Z11FarShortElevenRefinement (core45_far_short_eleven_refinement_of_exp_bound)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)
open OMA.Erdos1052Z11SmallElevenDivisorsBelow2362
  (core45_eleven_half_ne_1061 core45_eleven_half_ne_1097)
open OMA.Erdos1052Z11SmallElevenDivisorsBelow2764
  (core45_eleven_half_ne_1283 core45_eleven_half_ne_1361)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def upperMiddleElevenHalfIndices : List ℕ :=
  [977, 1181, 1223, 1229, 1279]

private def upperMiddleElevenExcluded : List ℕ :=
  [1061, 1097, 1283, 1361]

/-- Possible eleven half-indices at the middle far profile's exponent bound. -/
def farMiddleElevenHalfIndices : List ℕ :=
  farShortElevenRefinedHalves ++ upperMiddleElevenHalfIndices

theorem far_middle_eleven_catalog_eq :
    farMiddleElevenHalfIndices =
      [191, 193, 419, 421, 449, 457, 569, 607, 647, 787, 823, 829, 953,
        977, 1181, 1223, 1229, 1279] := by
  decide +kernel

theorem far_middle_eleven_catalog_counts :
    farMiddleElevenHalfIndices.length = 18 ∧ farMiddleElevenHalfIndices.toFinset.card = 18 := by
  decide +kernel

private theorem upper_middle_catalog_eq :
    elevenHalfPrimesBelow15369.filter (fun t =>
      decide (959 ≤ t ∧ t ≤ 1421 ∧ t ∉ upperMiddleElevenExcluded)) =
      upperMiddleElevenHalfIndices := by
  decide +kernel

/-- The low bound on the eleven exponent forces a prime half-index from the refined list. -/
theorem core45_eleven_half_mem_at_most_2842 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 2842) :
    (n.factorization 11 / 2).Prime ∧ n.factorization 11 / 2 ∈ farMiddleElevenHalfIndices := by
  have htPrime : (n.factorization 11 / 2).Prime := by
    by_contra hNonprime
    have hLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (heHi.trans_lt (by decide)) hNonprime).1
    omega
  refine ⟨htPrime, List.mem_append.mpr ?_⟩
  by_cases heShort : n.factorization 11 < 1919
  · exact Or.inl (core45_far_short_eleven_refinement_of_exp_bound h hS hm4 he4 hb hCore heShort htPrime)
  · have hPrev := core45_eleven_half_prime_mem_below_15369 h hS hm4 he4 hb hCore
      (heHi.trans_lt (by decide)) htPrime
    have hExtra : n.factorization 11 / 2 ∉ upperMiddleElevenExcluded := by
      intro ht
      simp only [upperMiddleElevenExcluded, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with h1061 | h1097 | h1283 | h1361
      · exact core45_eleven_half_ne_1061 h hS hm4 he4 hb hCore h1061
      · exact core45_eleven_half_ne_1097 h hS hm4 he4 hb hCore h1097
      · exact core45_eleven_half_ne_1283 h hS hm4 he4 hb hCore h1283
      · exact core45_eleven_half_ne_1361 h hS hm4 he4 hb hCore h1361
    apply Or.inr
    rw [← upper_middle_catalog_eq, List.mem_filter]
    exact ⟨hPrev, decide_eq_true ⟨by omega, by omega, hExtra⟩⟩

/-- The last retained half-index improves the exponent ceiling from 2842 to 2558. -/
theorem core45_eleven_le_2558_of_le_2842 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 2842) :
    n.factorization 11 ≤ 2558 := by
  have hMem := (core45_eleven_half_mem_at_most_2842 h hS hm4 he4 hb hCore heHi).2
  have hCatalog : ∀ t ∈ farMiddleElevenHalfIndices, t ≤ 1279 := by decide +kernel
  have ht := hCatalog _ hMem
  omega

#print axioms far_middle_eleven_catalog_eq
#print axioms far_middle_eleven_catalog_counts
#print axioms core45_eleven_half_mem_at_most_2842
#print axioms core45_eleven_le_2558_of_le_2842

end OMA.Erdos1052Z11FarMiddleElevenCatalog
