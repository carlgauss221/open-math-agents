import Erdos1052Z11SeventhExteriorCandidateCases
import Erdos1052Z11DivisorsAfterSmall1289301463Source
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeventhEligibilityFromMinimum

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (earlierCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11FifthSourceShape (bounded_source_shape)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SixthSourceSieve (sixthEarlierCandidates)
open OMA.Erdos1052Z11SeventhSourceSieve
  (seventhEarlierCandidates seventhSourcePairs seventh_earlier_floor seventh_source_cases)
open OMA.Erdos1052Z11SeventhCoreMultiplier (shape_in_seventh_multipliers)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor seventhCoreCandidates seventh_core_cases)
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source

/-- The first five list memberships place the earlier primes in the sixth source catalogue. -/
theorem sixth_earlier_subset {b p q r s t : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrList : r ∈ secondCandidates b)
    (hsList : s ∈ shortFourthCandidates b) (htList : t ∈ fifthCandidates b)
    (hrs : r < s) : ({p, q, r, s, t} : Finset ℕ) ⊆ sixthEarlierCandidates b := by
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  obtain ⟨_, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨hsSecond, _, hsHi⟩ := Finset.mem_filter.mp hsList
  intro d hd
  change d ∈ earlierCandidates b ∪ fifthCandidates b
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpFar)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hqFar)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrList, hrs.trans hsHi⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsSecond, hsHi⟩))
  · exact Finset.mem_union_right _ htList

/-- The first six list memberships place the earlier primes in the seventh source catalogue. -/
theorem seventh_earlier_subset {b p q r s t u : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrList : r ∈ secondCandidates b)
    (hsList : s ∈ shortFourthCandidates b) (htList : t ∈ fifthCandidates b)
    (huList : u ∈ sixthCandidates b) (hrs : r < s) :
    ({p, q, r, s, t, u} : Finset ℕ) ⊆ seventhEarlierCandidates b := by
  intro d hd
  have hPrior : d ∈ ({p, q, r, s, t} : Finset ℕ) ∨ d = u := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hd
  rcases hPrior with hEarlier | rfl
  · exact Finset.mem_union_left _ (sixth_earlier_subset hb hPair hrList hsList htList hrs hEarlier)
  · exact Finset.mem_union_right _ huList

-- An odd factor other than eleven in a least exterior successor is already in the prior set.
private theorem minimum_factors {m e x : ℕ} {P S : Finset ℕ}
    (hP : ∀ d ∈ P, d.Prime ∧ d ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ d ∈ P, (d + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ d ∈ P, d)
    (hxP : x ∈ P) (hMinimum : ∀ d ∈ P \ S, x ≤ d) :
    ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ x + 1 → d ∈ S := by
  have hxTwo := (hP x hxP).1.two_le
  exact factors_in_core_of_lt_twice_floor hP E
    (fun d hdP hdOut => hMinimum d (Finset.mem_sdiff.mpr ⟨hdP, hdOut⟩)) hxP (by omega)

/-- A least remaining seventh prime is core-supported or has a listed earlier source. -/
theorem seventh_eligibility_from_minimum {m e b u v : ℕ} {P U : Finset ℕ}
    (hP : ∀ d ∈ P, d.Prime ∧ d ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ d ∈ P, (d + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ d ∈ P, d)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCoreP : coreWith2179742219647188991 b ⊆ P)
    (hUP : U ⊆ P) (hUEarlier : U ⊆ seventhEarlierCandidates b)
    (hvP : v ∈ P) (hvOut : v ∉ coreWith2179742219647188991 b ∪ U)
    (hMinimum : ∀ d ∈ P \ (coreWith2179742219647188991 b ∪ U), v ≤ d)
    (hvHi : v < 1200000000000000000000000000) (huFloor : seventhCoreFloor b ≤ u) (huv : u < v) :
    v ∈ seventhCoreCandidates b ∨ ∃ d ∈ U, (d, v) ∈ seventhSourcePairs b := by
  have hFactors := minimum_factors hP E hvP hMinimum
  have hvPrime := (hP v hvP).1
  by_cases hSource : ∃ d ∈ U, d ∣ v + 1
  · obtain ⟨d, hd, hdvd⟩ := hSource
    have hFloors (c : ℕ) (hc : c ∈ U) := seventh_earlier_floor hb (hUEarlier hc)
    obtain ⟨a, j, haLo, haHi, hj, hEq⟩ :=
      bounded_source_shape (aMax := 24) (jMax := 6) hP E hm4 he4 hb hCoreP hUP hFloors
        hvP hvOut hFactors hvHi hd hdvd (by decide) (by decide) (by decide)
    exact Or.inr ⟨d, hd, seventh_source_cases hb (hUEarlier hd) haLo haHi hj hEq hvHi hvPrime⟩
  · have hCoreFactors (d : ℕ) (hdPrime : d.Prime) (hd2 : d ≠ 2) (hd11 : d ≠ 11)
        (hdvd : d ∣ v + 1) : d ∈ coreWith2179742219647188991 b :=
      (Finset.mem_union.mp (hFactors d hdPrime hd2 hd11 hdvd)).resolve_right
        (fun hd => hSource ⟨d, hd, hdvd⟩)
    have hvOutCore : v ∉ coreWith2179742219647188991 b := fun hv => hvOut (Finset.mem_union_left _ hv)
    obtain ⟨a, j, d, ha, hd, hEq⟩ :=
      shape_in_seventh_multipliers hP E hm4 he4 hb hCoreP hvP hvOutCore hCoreFactors hvHi
    exact Or.inl (seventh_core_cases hb hd ha hEq (huFloor.trans_lt huv) hvHi hvPrime)

end OMA.Erdos1052Z11SeventhEligibilityFromMinimum
