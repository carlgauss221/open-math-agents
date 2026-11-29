import Erdos1052Z11SecondSuppliesFirstAfterCore45
import Erdos1052Z11SecondCoreMultiplier
import Erdos1052Z11SecondCoreSieve
import Erdos1052Z11SecondCoreCandidatePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarExteriorPairsAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates second_candidate_cases)
open OMA.Erdos1052Z11SecondCoreCandidatePrimes (survivorPrimes prime_of_mem_survivorPrimes)
open OMA.Erdos1052Z11SecondSuppliesFirstAfterCore45 (far_second_cases_of_balance)
open OMA.Erdos1052Z11SuppliesFirstSieve (pairCandidates)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private free free_data from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

private def compatible (b p q : ℕ) : Prop :=
  p < q ∧ ¬ p ∣ q + 1 ∧ ∀ r ∈ free b, ¬ (r ∣ p + 1 ∧ r ∣ q + 1)

private instance (b p q : ℕ) : Decidable (compatible b p q) := by
  unfold compatible
  infer_instance

/-- Ordered pairs whose second successor is supported only by the original core and 2 and 11. -/
def independentPairs (b : ℕ) : Finset (ℕ × ℕ) :=
  (farCandidates b ×ˢ secondCandidates b).filter fun pq => compatible b pq.1 pq.2

/-- Include also the single pair whose second successor supplies the first prime. -/
def farExteriorPairs (b : ℕ) : Finset (ℕ × ℕ) := independentPairs b ∪ pairCandidates b

private theorem card_by_rows (b : ℕ) :
    (farExteriorPairs b).card =
      (∑ p ∈ farCandidates b, ((secondCandidates b).filter (compatible b p)).card) + 1 := by
  have hNotMem : (574669824898593973831, 1149339649797187947661) ∉ independentPairs b := by
    intro h
    exact (Finset.mem_filter.mp h).2.2.1 (by decide)
  rw [farExteriorPairs, pairCandidates, Finset.union_singleton, Finset.card_insert_of_notMem hNotMem]
  simp only [independentPairs, Finset.card_filter, Finset.sum_product]

/-- The two candidate pair tables, including the supplying pair, have these sizes. -/
theorem far_exterior_pair_counts :
    (farExteriorPairs 57541523965341613).card = 699 ∧
      (farExteriorPairs 57541523968855453).card = 587 := by
  rw [card_by_rows, card_by_rows]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem second_candidate_primality {b q : ℕ} (hb : b ∈ partners)
    (hq : q ∈ secondCandidates b) : q.Prime := by
  have hSub : ∀ b ∈ partners, secondCandidates b ⊆ survivorPrimes := by decide +kernel
  exact prime_of_mem_survivorPrimes (hSub b hb hq)

/-- Classify all ordered exterior pairs with both close primes absent. -/
theorem far_pair_cases_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hAbsent : ∀ c ∈ closePrimes, c ∉ P) :
    let C := coreWith2179742219647188991 b
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, (p, q) ∈ farExteriorPairs b ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) := by
  let C := coreWith2179742219647188991 b
  obtain ⟨p, hp, q, hq, hpq, hList, hUpper, hFirst, hSecond, hFactors, hSupplies⟩ :=
    far_second_cases_of_balance hP E hm4 he4 hb hCore hAbsent
  refine ⟨p, hp, q, hq, ?_, hFirst, hSecond⟩
  by_cases hDiv : p ∣ q + 1
  · obtain ⟨rfl, rfl⟩ := hSupplies hDiv
    exact Finset.mem_union_right _ (by simp [pairCandidates])
  apply Finset.mem_union_left
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  have hqC : q ∉ C := fun h => hqOut (Finset.mem_insert_of_mem h)
  have hFactorsC : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ q + 1 → r ∈ C := by
    intro r hrPrime hr2 hr11 hrDiv
    rcases Finset.mem_insert.mp (hFactors r hrPrime hr2 hr11 hrDiv) with rfl | hr
    · exact (hDiv hrDiv).elim
    · exact hr
  obtain ⟨a, j, d, ha, hd, hEq⟩ :=
    Erdos1052Z11SecondCoreMultiplier.shape_in_multipliers hP E hm4 he4 hb hCore
      hqP hqC hFactorsC hUpper
  have hFloor : ∀ b ∈ partners, ∀ p ∈ farCandidates b, 58922351164924629223 ≤ p := by
    decide +kernel
  have hqList := second_candidate_cases hb (hP q hqP).1 ha hd hEq
    (Nat.succ_le_of_lt ((hFloor b hb p hList).trans_lt hpq)) hUpper
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hList, hqList⟩, hpq, hDiv, ?_⟩
  intro r hr hBoth
  obtain ⟨hFree, hNoEleven, _⟩ := free_data b hb
  obtain ⟨hrPrime, hr2⟩ := hP r (hCore (hFree hr))
  obtain ⟨_, _, hUnique, _⟩ :=
    facts hP (supported_eleven (e := e)) E
  have hr11 : r ≠ 11 := fun eq => hNoEleven (eq ▸ hr)
  exact hpq.ne (hUnique r hrPrime hr2 (by simpa using hr11)
    p (Finset.mem_sdiff.mp hp).1 q hqP hBoth.1 hBoth.2)

/-- The first and second exterior simple divisors of n lie in the finite pair set. -/
theorem far_pair_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, (p, q) ∈ farExteriorPairs b ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hCoreData : ∀ b ∈ partners,
      2 ∉ coreWith2179742219647188991 b ∧ 11 ∉ coreWith2179742219647188991 b := by decide +kernel
  obtain ⟨hTwo, hEleven⟩ := hCoreData b hb
  have hCoreP : coreWith2179742219647188991 b ⊆ P := fun r hr =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(fun eq => hTwo (eq ▸ hr)), hCore hr⟩,
      by simpa using (show r ≠ 11 from fun eq => hEleven (eq ▸ hr))⟩
  have hAbsentP : ∀ c ∈ closePrimes, c ∉ P := by
    intro c hc hcP
    exact hAbsent c hc (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hcP).1))
  exact far_pair_cases_of_balance hP E hm4 he4 hb hCoreP hAbsentP

end OMA.Erdos1052Z11FarExteriorPairsAfterCore45
