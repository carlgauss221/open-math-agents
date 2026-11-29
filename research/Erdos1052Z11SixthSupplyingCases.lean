import Erdos1052Z11SixthExteriorAfterCore45
import Erdos1052Z11SixthSourceSieve
import Erdos1052Z11SixthSourcePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixthSupplyingCases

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
open OMA.Erdos1052Z11SixthExteriorAfterCore45 (far_sixth_minimum)
open OMA.Erdos1052Z11SixthSourceSieve (sixthEarlierCandidates sixthSourcePairs sixth_source_cases)
open OMA.Erdos1052Z11SixthSourcePrimes (sixthSourcePrimes prime_of_mem_sixthSourcePrimes)
open private far_floor from Erdos1052Z11SuppliesFirstShape
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

/-- Each listed pair has a prime sixth entry. -/
theorem sixth_source_pair_primality {b v u : ℕ} (hb : b ∈ partners) (hu : (v, u) ∈ sixthSourcePairs b) :
    u.Prime := by
  have checked : ∀ b ∈ partners, ∀ vu ∈ sixthSourcePairs b, vu.2 ∈ sixthSourcePrimes := by
    decide +kernel
  exact prime_of_mem_sixthSourcePrimes (checked b hb (v, u) hu)

/-- Every listed pair has the corresponding successor shape within the cutoff. -/
theorem listed_sixth_source_data {b v u : ℕ} (hb : b ∈ partners) (hu : (v, u) ∈ sixthSourcePairs b) :
    v ∈ sixthEarlierCandidates b ∧ v < u ∧ u < (10 : ℕ) ^ 26 ∧
      ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 20 ∧ j ≤ 5 ∧ u + 1 = 2 ^ a * 11 ^ j * v := by
  have checked : ∀ b ∈ partners, ∀ vu ∈ sixthSourcePairs b,
      vu.1 ∈ sixthEarlierCandidates b ∧ vu.1 < vu.2 ∧ vu.2 < (10 : ℕ) ^ 26 ∧
        ∃ (a : Fin 21) (j : Fin 6), 0 < a.val ∧ vu.2 + 1 = 2 ^ a.val * 11 ^ j.val * vu.1 := by
    decide +kernel
  obtain ⟨hv, hOrder, hHi, a, j, ha, hEq⟩ := checked b hb (v, u) hu
  exact ⟨hv, hOrder, hHi, a.val, j.val, ha, Nat.le_of_lt_succ a.isLt, Nat.le_of_lt_succ j.isLt, hEq⟩

/-- A sixth successor with an earlier exterior divisor is determined by one
such divisor and powers of 2 and 11. The resulting pairs are finite. -/
theorem far_sixth_supplying_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
      t ∈ fifthCandidates b ∧ fifthCoreFloor b ≤ s ∧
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
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ u + 1 → v ∈ C) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hPair, hrList, hsList, htList, hsFloor,
    hpq, hqr, hrs, hst, htu, huHi, hFirst, hSecond, hThird, hFourth, hFifth, hSixth,
    hSupport, htSource, huSupport⟩ := far_sixth_minimum h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  let U := ({p, q, r, s, t} : Finset ℕ)
  have hUnion : C ∪ U = insert t (insert s (insert r (insert q (insert p C)))) := by
    ext x
    simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    simp only [or_assoc, or_left_comm, or_comm]
  have hUP : U ⊆ P := by
    intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp hp).1
    · exact (Finset.mem_sdiff.mp hq).1
    · exact (Finset.mem_sdiff.mp hr).1
    · exact (Finset.mem_sdiff.mp hs).1
    · exact (Finset.mem_sdiff.mp ht).1
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  obtain ⟨_, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨hsSecond, _, hsHi⟩ := Finset.mem_filter.mp hsList
  have hUEarlier : U ⊆ sixthEarlierCandidates b := by
    intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpFar)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hqFar)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrList, hrs.trans hsHi⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsSecond, hsHi⟩))
    · exact Finset.mem_union_right _ htList
  have hpFloor := far_floor b hb p hpFar
  have hUFloors (v : ℕ) (hv : v ∈ U) : 58922351164924629223 ≤ v := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact hpFloor
    · exact hpFloor.trans hpq.le
    · exact hpFloor.trans (hpq.trans hqr).le
    · exact hpFloor.trans (hpq.trans (hqr.trans hrs)).le
    · exact hpFloor.trans (hpq.trans (hqr.trans (hrs.trans hst))).le
  obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
  rw [← hUnion] at huOut huSupport
  have hSupplying (v : ℕ) (hv : v ∈ U) (hDiv : v ∣ u + 1) :
      (v, u) ∈ sixthSourcePairs b ∧
        ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 20 ∧ j ≤ 5 ∧ u + 1 = 2 ^ a * 11 ^ j * v := by
    obtain ⟨a, j, haLo, haHi, hj, hEq⟩ := bounded_source_shape (aMax := 20) (jMax := 5) hP E hm4 he4 hb hCoreP hUP hUFloors
      huP huOut huSupport huHi hv hDiv (by decide) (by decide) (by decide)
    exact ⟨sixth_source_cases hb (hUEarlier hv) haLo haHi hj hEq huHi (hP u huP).1,
      a, j, haLo, haHi, hj, hEq⟩
  have hUnique (v : ℕ) (hv : v ∈ U) (w : ℕ) (hw : w ∈ U)
      (hvDiv : v ∣ u + 1) (hwDiv : w ∣ u + 1) : v = w := by
    by_contra hNe
    have hCoprime := (Nat.coprime_primes (hP v (hUP hv)).1 (hP w (hUP hw)).1).mpr hNe
    have hLe := Nat.le_of_dvd (Nat.succ_pos u) (hCoprime.mul_dvd_of_dvd_of_dvd hvDiv hwDiv)
    have hTooLarge := (Nat.mul_le_mul (hUFloors v hv) (hUFloors w hw)).trans
      (hLe.trans (Nat.succ_le_of_lt huHi))
    exact (by decide : ¬ 58922351164924629223 * 58922351164924629223 ≤ (10 : ℕ) ^ 26) hTooLarge
  refine ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hPair, hrList, hsList, htList, hsFloor,
    hpq, hqr, hrs, hst, htu, huHi, hFirst, hSecond, hThird, hFourth, hFifth, hSixth,
    hSupport, htSource, ?_, hSupplying, hUnique, ?_⟩
  · rw [← hUnion]
    exact huSupport
  · intro hNoSource v hvPrime hv2 hv11 hvDiv
    exact (Finset.mem_union.mp (huSupport v hvPrime hv2 hv11 hvDiv)).resolve_right
      (fun hv => hNoSource v hv hvDiv)

end OMA.Erdos1052Z11SixthSupplyingCases
