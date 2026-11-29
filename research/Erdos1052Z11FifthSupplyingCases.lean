import Erdos1052Z11FifthExteriorAfterCore45
import Erdos1052Z11FifthSourceShape
import Erdos1052Z11FifthSourceSieve
import Erdos1052Z11FifthSourcePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FifthSupplyingCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorAfterCore45 (far_fifth_minimum)
open OMA.Erdos1052Z11FifthSourceShape (fifth_source_shape)
open OMA.Erdos1052Z11FifthSourceSieve (earlierCandidates fifthSourcePairs fifth_source_cases)
open OMA.Erdos1052Z11FifthSourcePrimes (fifthSourcePrimes prime_of_mem_fifthSourcePrimes)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 17000
set_option maxHeartbeats 6500000

theorem fifth_source_pair_primality {b v t : ℕ} (hb : b ∈ partners) (ht : (v, t) ∈ fifthSourcePairs b) :
    t.Prime := by
  have checked : ∀ b ∈ partners, ∀ vt ∈ fifthSourcePairs b, vt.2 ∈ fifthSourcePrimes := by
    decide +kernel
  exact prime_of_mem_fifthSourcePrimes (checked b hb (v, t) ht)

/-- Each listed pair satisfies the stated successor equation in the finite range. -/
theorem listed_fifth_source_shape {b v t : ℕ} (hb : b ∈ partners) (ht : (v, t) ∈ fifthSourcePairs b) :
    ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 14 ∧ j ≤ 3 ∧ t + 1 = 2 ^ a * 11 ^ j * v := by
  have checked : ∀ b ∈ partners, ∀ vt ∈ fifthSourcePairs b,
      ∃ (a : Fin 15) (j : Fin 4), 0 < a.val ∧ vt.2 + 1 = 2 ^ a.val * 11 ^ j.val * vt.1 := by
    decide +kernel
  obtain ⟨a, j, ha, hEq⟩ := checked b hb (v, t) ht
  exact ⟨a.val, j.val, ha, Nat.le_of_lt_succ a.isLt, Nat.le_of_lt_succ j.isLt, hEq⟩

/-- Classify the fifth prime if its successor supplies an earlier exterior prime. -/
theorem far_fifth_supplying_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < 1200000000000000000000000 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ x + 1 → v ∈ C) ∧
      (∀ v ∈ ({p, q, r, s} : Finset ℕ), v ∣ t + 1 → (v, t) ∈ fifthSourcePairs b) ∧
      (∀ v ∈ ({p, q, r, s} : Finset ℕ), ∀ w ∈ ({p, q, r, s} : Finset ℕ),
        v ∣ t + 1 → w ∣ t + 1 → v = w) ∧
      ((∀ v ∈ ({p, q, r, s} : Finset ℕ), ¬ v ∣ t + 1) →
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ t + 1 → v ∈ C) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hPair, hrList, hsList, hpq, hqr, hrs, hst, htHi,
    hFirst, hSecond, hThird, hFourth, hFifth, hSupport, htSupport⟩ :=
    far_fifth_minimum h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  let U := ({p, q, r, s} : Finset ℕ)
  have hUnion : C ∪ U = insert s (insert r (insert q (insert p C))) := by
    ext x
    simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hx | hx | hx | hx | hx)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inl hx)
      · exact Or.inl hx
    · rintro (hx | hx | hx | hx | hx)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inl hx)
      · exact Or.inl hx
  have hUP : U ⊆ P := by
    intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp hp).1
    · exact (Finset.mem_sdiff.mp hq).1
    · exact (Finset.mem_sdiff.mp hr).1
    · exact (Finset.mem_sdiff.mp hs).1
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  obtain ⟨_, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨hsSecond, _, hsHi⟩ := Finset.mem_filter.mp hsList
  have hUEarlier : U ⊆ earlierCandidates b := by
    intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ hpFar
    · exact Finset.mem_union_left _ hqFar
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrList, hrs.trans hsHi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsSecond, hsHi⟩)
  have hEarlierFloor : ∀ b ∈ partners, ∀ v ∈ earlierCandidates b, 58922351164924629223 ≤ v := by
    decide +kernel
  have hUFloors (v : ℕ) (hv : v ∈ U) : 58922351164924629223 ≤ v :=
    hEarlierFloor b hb v (hUEarlier hv)
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  rw [← hUnion] at htOut htSupport
  have hSupplying (v : ℕ) (hv : v ∈ U) (hvDiv : v ∣ t + 1) : (v, t) ∈ fifthSourcePairs b := by
    obtain ⟨a, j, haLo, haHi, hj, hEq⟩ :=
      fifth_source_shape hP E hm4 he4 hb hCoreP hUP hUFloors htP htOut htSupport htHi hv hvDiv
    exact fifth_source_cases hb (hUEarlier hv) haLo haHi hj hEq htHi (hP t htP).1
  have hUnique (v : ℕ) (hv : v ∈ U) (w : ℕ) (hw : w ∈ U)
      (hvDiv : v ∣ t + 1) (hwDiv : w ∣ t + 1) : v = w := by
    by_contra hNe
    have hCoprime := (Nat.coprime_primes (hP v (hUP hv)).1 (hP w (hUP hw)).1).mpr hNe
    have hLe := Nat.le_of_dvd (Nat.succ_pos t) (hCoprime.mul_dvd_of_dvd_of_dvd hvDiv hwDiv)
    have hTooLarge := (Nat.mul_le_mul (hUFloors v hv) (hUFloors w hw)).trans
      (hLe.trans (Nat.succ_le_of_lt htHi))
    exact (by decide : ¬ 58922351164924629223 * 58922351164924629223 ≤ 1200000000000000000000000) hTooLarge
  refine ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hPair, hrList, hsList, hpq, hqr, hrs, hst, htHi,
    hFirst, hSecond, hThird, hFourth, hFifth, hSupport, hSupplying, hUnique, ?_⟩
  intro hNoSource v hvPrime hv2 hv11 hvDiv
  exact (Finset.mem_union.mp (htSupport v hvPrime hv2 hv11 hvDiv)).resolve_right
    (fun hv => hNoSource v hv hvDiv)

end OMA.Erdos1052Z11FifthSupplyingCases
