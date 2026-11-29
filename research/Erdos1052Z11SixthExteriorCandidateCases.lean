import Erdos1052Z11SixthSupplyingCases
import Erdos1052Z11SixthCoreSieve
import Erdos1052Z11SixthCorePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixthExteriorCandidateCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (fifthSourcePairs)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthSourceSieve (sixthSourcePairs)
open OMA.Erdos1052Z11SixthSupplyingCases (far_sixth_supplying_cases sixth_source_pair_primality)
open OMA.Erdos1052Z11SixthCoreMultiplier (shape_in_sixth_multipliers)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor sixthCoreCandidates sixth_core_cases)
open OMA.Erdos1052Z11SixthCorePrimes (sixthCorePrimes prime_of_mem_sixthCorePrimes)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

/-- Candidate sixth primes, including both possible origins of their successor factors. -/
def sixthCandidates (b : ℕ) : Finset ℕ :=
  sixthCoreCandidates b ∪ (sixthSourcePairs b).image Prod.snd

theorem sixth_exterior_candidate_counts :
    (sixthCandidates 57541523965341613).card = 219 ∧
      (sixthCandidates 57541523968855453).card = 211 := by
  decide +kernel

theorem sixth_candidate_primality {b u : ℕ} (hb : b ∈ partners) (hu : u ∈ sixthCandidates b) :
    u.Prime := by
  rcases Finset.mem_union.mp hu with hCore | hSource
  · have hCheck : ∀ b ∈ partners, sixthCoreCandidates b ⊆ sixthCorePrimes := by
      decide +kernel
    exact prime_of_mem_sixthCorePrimes (hCheck b hb hCore)
  · obtain ⟨⟨v, u'⟩, hPair, rfl⟩ := Finset.mem_image.mp hSource
    exact sixth_source_pair_primality hb hPair

/-- The sixth exterior prime belongs to the combined list, with the source
classification and all six ordered minima on the original number. -/
theorem far_sixth_candidate_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)), ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < (10 : ℕ) ^ 26 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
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
      ((∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ¬ v ∣ u + 1) → u ∈ sixthCoreCandidates b) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hPair, hrList, hsList, htList, hsFloor,
    hpq, hqr, hrs, hst, htu, huHi, hFirst, hSecond, hThird, hFourth, hFifth, hSixth,
    hSupport, htSource, huSupport, huSource, huUnique, huCore⟩ :=
    far_sixth_supplying_cases h hS hm4 he4 hb hCore hAbsent
  have hCheck : ∀ b ∈ partners, ∀ t ∈ fifthCandidates b, sixthCoreFloor b ≤ t := by
    decide +kernel
  have htFloor := hCheck b hb t htList
  have huCoreList (hNoSource : ∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ¬ v ∣ u + 1) :
      u ∈ sixthCoreCandidates b := by
    obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
    obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
    have huOutC : u ∉ C := by
      intro hMem
      exact huOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hMem)))))
    obtain ⟨a, j, d, ha, hd, hEq⟩ :=
      shape_in_sixth_multipliers hP E hm4 he4 hb hCoreP huP huOutC (huCore hNoSource) huHi
    exact sixth_core_cases hb hd ha hEq (htFloor.trans_lt htu) huHi (hP u huP).1
  have huList : u ∈ sixthCandidates b := by
    by_cases hSupplied : ∃ v ∈ ({p, q, r, s, t} : Finset ℕ), v ∣ u + 1
    · obtain ⟨v, hv, hd⟩ := hSupplied
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v, u), (huSource v hv hd).1, rfl⟩)
    · exact Finset.mem_union_left _ (huCoreList fun v hv hd => hSupplied ⟨v, hv, hd⟩)
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hPair, hrList, hsList, htList, huList,
    hsFloor, htFloor, hpq, hqr, hrs, hst, htu, huHi, hFirst, hSecond, hThird, hFourth, hFifth, hSixth,
    hSupport, htSource, huSupport, huSource, huUnique, huCore, huCoreList⟩

end OMA.Erdos1052Z11SixthExteriorCandidateCases
