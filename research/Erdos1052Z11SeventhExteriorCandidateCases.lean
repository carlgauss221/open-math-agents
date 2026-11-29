import Erdos1052Z11SeventhSupplyingCases
import Erdos1052Z11SeventhCoreSieve
import Erdos1052Z11SeventhCorePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeventhExteriorCandidateCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (fifthSourcePairs)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthSourceSieve (sixthSourcePairs)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor sixthCoreCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhSourcePairs)
open OMA.Erdos1052Z11SeventhSupplyingCases (far_seventh_supplying_cases seventh_source_pair_primality)
open OMA.Erdos1052Z11SeventhCoreMultiplier (shape_in_seventh_multipliers)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor seventhCoreCandidates seventh_core_cases)
open OMA.Erdos1052Z11SeventhCorePrimes (seventhCorePrimes prime_of_mem_seventhCorePrimes)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

/-- The two possibilities for the prime factors of the seventh successor give the combined list. -/
def seventhCandidates (b : ℕ) : Finset ℕ :=
  seventhCoreCandidates b ∪ (seventhSourcePairs b).image Prod.snd

theorem seventh_exterior_candidate_counts :
    (seventhCandidates 57541523965341613).card = 326 ∧
      (seventhCandidates 57541523968855453).card = 313 := by
  decide +kernel

theorem seventh_candidate_primality {b v : ℕ} (hb : b ∈ partners) (hv : v ∈ seventhCandidates b) :
    v.Prime := by
  rcases Finset.mem_union.mp hv with hCore | hSource
  · have hCheck : ∀ b ∈ partners, seventhCoreCandidates b ⊆ seventhCorePrimes := by
      decide +kernel
    exact prime_of_mem_seventhCorePrimes (hCheck b hb hCore)
  · obtain ⟨⟨d, v'⟩, hPair, rfl⟩ := Finset.mem_image.mp hSource
    exact seventh_source_pair_primality hb hPair

/-- The seventh ordered exterior prime is in the combined list on the original number. -/
theorem far_seventh_candidate_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)), ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ u < (10 : ℕ) ^ 26 ∧ v < 1200000000000000000000000000 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))), v ≤ x) ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ x + 1 → v ∈ C) ∧
      (∀ v ∈ ({p, q, r, s} : Finset ℕ), v ∣ t + 1 → (v, t) ∈ fifthSourcePairs b) ∧
      (∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ u + 1 →
        v ∈ insert t (insert s (insert r (insert q (insert p C))))) ∧
      (∀ v ∈ ({p, q, r, s, t} : Finset ℕ), v ∣ u + 1 →
        (v, u) ∈ sixthSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 20 ∧ j ≤ 5 ∧ u + 1 = 2 ^ a * 11 ^ j * v) ∧
      (∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ∀ w ∈ ({p, q, r, s, t} : Finset ℕ),
        v ∣ u + 1 → w ∣ u + 1 → v = w) ∧
      ((∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ¬ v ∣ u + 1) →
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ u + 1 → v ∈ C) ∧
      ((∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ¬ v ∣ u + 1) → u ∈ sixthCoreCandidates b) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 →
        d ∈ insert u (insert t (insert s (insert r (insert q (insert p C)))))) ∧
      (∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), d ∣ v + 1 →
        (d, v) ∈ seventhSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 24 ∧ j ≤ 6 ∧ v + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u} : Finset ℕ),
        d ∣ v + 1 → e ∣ v + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ¬ d ∣ v + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 → d ∈ C) ∧
      ((∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ¬ d ∣ v + 1) → v ∈ seventhCoreCandidates b) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, hPair, hrList, hsList, htList, huList,
    hsFloor, htFloor, hpq, hqr, hrs, hst, htu, huv, huHi, hvHi, hFirst, hSecond, hThird, hFourth,
    hFifth, hSixth, hSeventh, hSupport, htSource, huSupport, huSource, huUnique, huCore, huCoreList,
    hvSupport, hvSource, hvUnique, hvCore⟩ := far_seventh_supplying_cases h hS hm4 he4 hb hCore hAbsent
  have hCheck : ∀ b ∈ partners, ∀ u ∈ sixthCandidates b, seventhCoreFloor b ≤ u := by
    decide +kernel
  have huFloor := hCheck b hb u huList
  have hvCoreList (hNoSource : ∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ¬ d ∣ v + 1) :
      v ∈ seventhCoreCandidates b := by
    obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
    obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
    have hvOutC : v ∉ C := by
      intro hMem
      exact hvOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hMem))))))
    obtain ⟨a, j, d, ha, hd, hEq⟩ :=
      shape_in_seventh_multipliers hP E hm4 he4 hb hCoreP hvP hvOutC (hvCore hNoSource) hvHi
    exact seventh_core_cases hb hd ha hEq (huFloor.trans_lt huv) hvHi (hP v hvP).1
  have hvList : v ∈ seventhCandidates b := by
    by_cases hSupplied : ∃ d ∈ ({p, q, r, s, t, u} : Finset ℕ), d ∣ v + 1
    · obtain ⟨d, hd, hDiv⟩ := hSupplied
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(d, v), (hvSource d hd hDiv).1, rfl⟩)
    · exact Finset.mem_union_left _ (hvCoreList fun d hd hDiv => hSupplied ⟨d, hd, hDiv⟩)
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, hPair, hrList, hsList, htList, huList, hvList,
    hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv, huHi, hvHi, hFirst, hSecond, hThird, hFourth,
    hFifth, hSixth, hSeventh, hSupport, htSource, huSupport, huSource, huUnique, huCore, huCoreList,
    hvSupport, hvSource, hvUnique, hvCore, hvCoreList⟩

end OMA.Erdos1052Z11SeventhExteriorCandidateCases
