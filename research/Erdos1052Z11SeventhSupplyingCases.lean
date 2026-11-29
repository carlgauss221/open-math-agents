import Erdos1052Z11ShortSeventhExterior
import Erdos1052Z11SeventhSourceSieve
import Erdos1052Z11SeventhSourcePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeventhSupplyingCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (earlierCandidates fifthSourcePairs)
open OMA.Erdos1052Z11FifthSourceShape (bounded_source_shape)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor sixthCoreCandidates)
open OMA.Erdos1052Z11SixthSourceSieve (sixthEarlierCandidates sixthSourcePairs)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11ShortSeventhExterior (far_seventh_short_minimum)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhEarlierCandidates seventhSourcePairs seventh_source_cases)
open OMA.Erdos1052Z11SeventhSourcePrimes (seventhSourcePrimes prime_of_mem_seventhSourcePrimes)
open private far_floor from Erdos1052Z11SuppliesFirstShape
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

/-- Each listed pair has a prime seventh entry. -/
theorem seventh_source_pair_primality {b d v : ℕ} (hb : b ∈ partners) (hv : (d, v) ∈ seventhSourcePairs b) :
    v.Prime := by
  have checked : ∀ b ∈ partners, ∀ dv ∈ seventhSourcePairs b, dv.2 ∈ seventhSourcePrimes := by
    decide +kernel
  exact prime_of_mem_seventhSourcePrimes (checked b hb (d, v) hv)

/-- Every listed pair lies in the cutoff and has the stated successor shape. -/
theorem listed_seventh_source_data {b d v : ℕ} (hb : b ∈ partners) (hv : (d, v) ∈ seventhSourcePairs b) :
    d ∈ seventhEarlierCandidates b ∧ d < v ∧ v < 1200000000000000000000000000 ∧
      ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 24 ∧ j ≤ 6 ∧ v + 1 = 2 ^ a * 11 ^ j * d := by
  have checked : ∀ b ∈ partners, ∀ dv ∈ seventhSourcePairs b,
      dv.1 ∈ seventhEarlierCandidates b ∧ dv.1 < dv.2 ∧ dv.2 < 1200000000000000000000000000 ∧
        ∃ (a : Fin 25) (j : Fin 7), 0 < a.val ∧ dv.2 + 1 = 2 ^ a.val * 11 ^ j.val * dv.1 := by
    decide +kernel
  obtain ⟨hd, hOrder, hHi, a, j, ha, hEq⟩ := checked b hb (d, v) hv
  exact ⟨hd, hOrder, hHi, a.val, j.val, ha, Nat.le_of_lt_succ a.isLt, Nat.le_of_lt_succ j.isLt, hEq⟩

/-- When the seventh successor has an earlier exterior prime factor, that
factor is unique and determines a pair in the bounded source list. -/
theorem far_seventh_supplying_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧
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
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 → d ∈ C) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, hPair, hrList, hsList, htList, huList,
    hsFloor, htFloor, hpq, hqr, hrs, hst, htu, huv, huHi, hvHi, hFirst, hSecond, hThird, hFourth,
    hFifth, hSixth, hSeventh, hSupport, htSource, huSupport, huSource, huUnique, huCore, huCoreList,
    hvSupport⟩ := far_seventh_short_minimum h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  let U := ({p, q, r, s, t, u} : Finset ℕ)
  have hUnion : C ∪ U = insert u (insert t (insert s (insert r (insert q (insert p C))))) := by
    ext x
    simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    simp only [or_assoc, or_left_comm, or_comm]
  have hUP : U ⊆ P := by
    intro d hd
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp hp).1
    · exact (Finset.mem_sdiff.mp hq).1
    · exact (Finset.mem_sdiff.mp hr).1
    · exact (Finset.mem_sdiff.mp hs).1
    · exact (Finset.mem_sdiff.mp ht).1
    · exact (Finset.mem_sdiff.mp hu).1
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  obtain ⟨_, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨hsSecond, _, hsHi⟩ := Finset.mem_filter.mp hsList
  have hUEarlier : U ⊆ seventhEarlierCandidates b := by
    intro d hd
    change d ∈ (earlierCandidates b ∪ fifthCandidates b) ∪ sixthCandidates b
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hpFar))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hqFar))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrList, hrs.trans hsHi⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsSecond, hsHi⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ htList)
    · exact Finset.mem_union_right _ huList
  have hpFloor := far_floor b hb p hpFar
  have hUFloors (d : ℕ) (hd : d ∈ U) : 58922351164924629223 ≤ d := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpFloor
    · exact hpFloor.trans hpq.le
    · exact hpFloor.trans (hpq.trans hqr).le
    · exact hpFloor.trans (hpq.trans (hqr.trans hrs)).le
    · exact hpFloor.trans (hpq.trans (hqr.trans (hrs.trans hst))).le
    · exact hpFloor.trans (hpq.trans (hqr.trans (hrs.trans (hst.trans htu)))).le
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  rw [← hUnion] at hvOut hvSupport
  have hSupplying (d : ℕ) (hd : d ∈ U) (hDiv : d ∣ v + 1) :
      (d, v) ∈ seventhSourcePairs b ∧
        ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 24 ∧ j ≤ 6 ∧ v + 1 = 2 ^ a * 11 ^ j * d := by
    obtain ⟨a, j, haLo, haHi, hj, hEq⟩ := bounded_source_shape (aMax := 24) (jMax := 6) hP E hm4 he4 hb
      hCoreP hUP hUFloors hvP hvOut hvSupport hvHi hd hDiv (by decide) (by decide) (by decide)
    exact ⟨seventh_source_cases hb (hUEarlier hd) haLo haHi hj hEq hvHi (hP v hvP).1,
      a, j, haLo, haHi, hj, hEq⟩
  have hUnique (d : ℕ) (hd : d ∈ U) (e : ℕ) (he : e ∈ U)
      (hdDiv : d ∣ v + 1) (heDiv : e ∣ v + 1) : d = e := by
    by_contra hNe
    have hCoprime := (Nat.coprime_primes (hP d (hUP hd)).1 (hP e (hUP he)).1).mpr hNe
    have hLe := Nat.le_of_dvd (Nat.succ_pos v) (hCoprime.mul_dvd_of_dvd_of_dvd hdDiv heDiv)
    have hTooLarge := (Nat.mul_le_mul (hUFloors d hd) (hUFloors e he)).trans
      (hLe.trans (Nat.succ_le_of_lt hvHi))
    exact (by decide : ¬ 58922351164924629223 * 58922351164924629223 ≤ 1200000000000000000000000000) hTooLarge
  refine ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, hPair, hrList, hsList, htList, huList,
    hsFloor, htFloor, hpq, hqr, hrs, hst, htu, huv, huHi, hvHi, hFirst, hSecond, hThird, hFourth,
    hFifth, hSixth, hSeventh, hSupport, htSource, huSupport, huSource, huUnique, huCore, huCoreList,
    ?_, hSupplying, hUnique, ?_⟩
  · rw [← hUnion]
    exact hvSupport
  · intro hNoSource d hdPrime hd2 hd11 hdDiv
    exact (Finset.mem_union.mp (hvSupport d hdPrime hd2 hd11 hdDiv)).resolve_right
      (fun hd => hNoSource d hd hdDiv)

end OMA.Erdos1052Z11SeventhSupplyingCases
