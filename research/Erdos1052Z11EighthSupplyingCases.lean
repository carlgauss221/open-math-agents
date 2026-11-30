import Erdos1052Z11ShortEighthExterior
import Erdos1052Z11EighthSourceSieve
import Erdos1052Z11EighthSourcePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EighthSupplyingCases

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
open OMA.Erdos1052Z11ShortEighthExterior (far_eighth_short_minimum)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhEarlierCandidates seventhSourcePairs)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor seventhCoreCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11EighthSourceSieve
  (eighthEarlierCandidates eighthSourcePairs eighth_earlier_floor eighth_source_cases)
open OMA.Erdos1052Z11EighthSourcePrimes (eighthSourcePrimes prime_of_mem_eighthSourcePrimes)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

/-- Each listed pair has a prime eighth entry. -/
theorem eighth_source_pair_primality {b d w : ℕ} (hb : b ∈ partners) (hw : (d, w) ∈ eighthSourcePairs b) :
    w.Prime := by
  have checked : ∀ b ∈ partners, ∀ dv ∈ eighthSourcePairs b, dv.2 ∈ eighthSourcePrimes := by
    decide +kernel
  exact prime_of_mem_eighthSourcePrimes (checked b hb (d, w) hw)

/-- Every listed pair lies in the cutoff and has the stated successor shape. -/
theorem listed_eighth_source_data {b d w : ℕ} (hb : b ∈ partners) (hw : (d, w) ∈ eighthSourcePairs b) :
    d ∈ eighthEarlierCandidates b ∧ d < w ∧ w < 11000000000000000000000000000 ∧
      ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ w + 1 = 2 ^ a * 11 ^ j * d := by
  have checked : ∀ b ∈ partners, ∀ dv ∈ eighthSourcePairs b,
      dv.1 ∈ eighthEarlierCandidates b ∧ dv.1 < dv.2 ∧ dv.2 < 11000000000000000000000000000 ∧
        ∃ (a : Fin 28) (j : Fin 8), 0 < a.val ∧ dv.2 + 1 = 2 ^ a.val * 11 ^ j.val * dv.1 := by
    decide +kernel
  obtain ⟨hd, hOrder, hHi, a, j, ha, hEq⟩ := checked b hb (d, w) hw
  exact ⟨hd, hOrder, hHi, a.val, j.val, ha, Nat.le_of_lt_succ a.isLt, Nat.le_of_lt_succ j.isLt, hEq⟩

/-- If an earlier exterior prime divides the eighth successor, it is unique
and determines a pair in the bounded list. -/
theorem far_eighth_supplying_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ u < (10 : ℕ) ^ 26 ∧ v < 1200000000000000000000000000 ∧
      w < 11000000000000000000000000000 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))), v ≤ x) ∧
      (∀ x ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))), w ≤ x) ∧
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
      ((∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ¬ d ∣ v + 1) → v ∈ seventhCoreCandidates b) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ w + 1 →
        d ∈ insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), d ∣ w + 1 →
        (d, w) ∈ eighthSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ w + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u, v} : Finset ℕ),
        d ∣ w + 1 → e ∣ w + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), ¬ d ∣ w + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ w + 1 → d ∈ C) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, hPair, hrList, hsList, htList, huList,
    hvList, hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv, hvw, huHi, hvHi, hwHi, hFirst,
    hSecond, hThird, hFourth, hFifth, hSixth, hSeventh, hEighth, hSupport, htSource, huSupport, huSource,
    huUnique, huCore, huCoreList, hvSupport, hvSource, hvUnique, hvCore, hvCoreList, hwSupport⟩ :=
    far_eighth_short_minimum h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  let U := ({p, q, r, s, t, u, v} : Finset ℕ)
  have hUnion : C ∪ U = insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))) := by
    ext x
    simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    simp only [or_assoc, or_left_comm, or_comm]
  have hUP : U ⊆ P := by
    intro d hd
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp hp).1
    · exact (Finset.mem_sdiff.mp hq).1
    · exact (Finset.mem_sdiff.mp hr).1
    · exact (Finset.mem_sdiff.mp hs).1
    · exact (Finset.mem_sdiff.mp ht).1
    · exact (Finset.mem_sdiff.mp hu).1
    · exact (Finset.mem_sdiff.mp hv).1
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  obtain ⟨_, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨hsSecond, _, hsHi⟩ := Finset.mem_filter.mp hsList
  have hUEarlier : U ⊆ eighthEarlierCandidates b := by
    intro d hd
    change d ∈ ((earlierCandidates b ∪ fifthCandidates b) ∪ sixthCandidates b) ∪ seventhCandidates b
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hpFar)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hqFar)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrList, hrs.trans hsHi⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsSecond, hsHi⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ htList))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ huList)
    · exact Finset.mem_union_right _ hvList
  have hUFloors (d : ℕ) (hd : d ∈ U) : 58922351164924629223 ≤ d :=
    eighth_earlier_floor hb (hUEarlier hd)
  obtain ⟨hwP, hwOut⟩ := Finset.mem_sdiff.mp hw
  rw [← hUnion] at hwOut hwSupport
  have hSupplying (d : ℕ) (hd : d ∈ U) (hDiv : d ∣ w + 1) :
      (d, w) ∈ eighthSourcePairs b ∧
        ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ w + 1 = 2 ^ a * 11 ^ j * d := by
    obtain ⟨a, j, haLo, haHi, hj, hEq⟩ := bounded_source_shape (aMax := 27) (jMax := 7) hP E hm4 he4 hb
      hCoreP hUP hUFloors hwP hwOut hwSupport hwHi hd hDiv (by decide) (by decide) (by decide)
    exact ⟨eighth_source_cases hb (hUEarlier hd) haLo haHi hj hEq hwHi (hP w hwP).1,
      a, j, haLo, haHi, hj, hEq⟩
  have hUnique (d : ℕ) (hd : d ∈ U) (e : ℕ) (he : e ∈ U)
      (hdDiv : d ∣ w + 1) (heDiv : e ∣ w + 1) : d = e := by
    by_contra hNe
    have hCoprime := (Nat.coprime_primes (hP d (hUP hd)).1 (hP e (hUP he)).1).mpr hNe
    have hLe := Nat.le_of_dvd (Nat.succ_pos w) (hCoprime.mul_dvd_of_dvd_of_dvd hdDiv heDiv)
    have hTooLarge := (Nat.mul_le_mul (hUFloors d hd) (hUFloors e he)).trans
      (hLe.trans (Nat.succ_le_of_lt hwHi))
    exact (by decide : ¬ 58922351164924629223 * 58922351164924629223 ≤ 11000000000000000000000000000) hTooLarge
  have hwSupport' (d : ℕ) (hdPrime : d.Prime) (hd2 : d ≠ 2) (hd11 : d ≠ 11) (hdDiv : d ∣ w + 1) :
      d ∈ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))) := by
    rw [← hUnion]
    exact hwSupport d hdPrime hd2 hd11 hdDiv
  refine ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, hPair, hrList, hsList, htList, huList,
    hvList, hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv, hvw, huHi, hvHi, hwHi, hFirst,
    hSecond, hThird, hFourth, hFifth, hSixth, hSeventh, hEighth, hSupport, htSource, huSupport, huSource,
    huUnique, huCore, huCoreList, hvSupport, hvSource, hvUnique, hvCore, hvCoreList, hwSupport',
    hSupplying, hUnique, ?_⟩
  intro hNoSource d hdPrime hd2 hd11 hdDiv
  exact (Finset.mem_union.mp (hwSupport d hdPrime hd2 hd11 hdDiv)).resolve_right
    (fun hd => hNoSource d hd hdDiv)

end OMA.Erdos1052Z11EighthSupplyingCases
