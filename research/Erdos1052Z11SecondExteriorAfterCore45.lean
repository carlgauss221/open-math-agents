import Erdos1052Z11OddSupportAndSecondExterior
import Erdos1052Z11ExteriorCapAfterInsert
import Erdos1052Z11SecondExteriorCaps

namespace OMA.Erdos1052Z11SecondExteriorAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11LeastPrimeCandidatesAfterCore45 (leastPrimeCandidates least_prime_cases_of_balance)
open OMA.Erdos1052Z11ExteriorCore45Certificates (available_count seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorCapAfterInsert (least_exterior_after_insert_lt)
open OMA.Erdos1052Z11SecondExteriorCaps
  (any_first_cap far_first_cap first_ge far_first_ge any_delta_lt far_delta_lt)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- A uniform cutoff for the second prime, strengthened when the first prime is outside the close list. -/
theorem second_exterior_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) :
    let C := coreWith2179742219647188991 b
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, p < q ∧ p ∈ leastPrimeCandidates b ∧
      q < 23000000000000000000000 ∧ (p ∉ closePrimes → q < 6700000000000000000000) ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ q + 1 → r ∈ insert p C) := by
  let C := coreWith2179742219647188991 b
  obtain ⟨p, hp, hpList, hMin, _⟩ := least_prime_cases_of_balance hP E hm4 he4 hb hCore
  obtain ⟨hpP, hpOutside⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  have hCount : (availableCoreFactors C).card + 1 ≤ 18 := by
    change (availableCoreFactors (coreWith2179742219647188991 b)).card + 1 ≤ 18
    rw [available_count b hb]
  obtain ⟨q, hq, hUpper, hFar, hSecond, hFactors⟩ :
      ∃ q ∈ P \ insert p C, q < 23000000000000000000000 ∧
        (p ∉ closePrimes → q < 6700000000000000000000) ∧
        (∀ r ∈ P \ insert p C, q ≤ r) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ q + 1 → r ∈ insert p C) := by
    by_cases hpClose : p ∈ closePrimes
    · obtain ⟨q, hq, hUpper, hLeast, hFactors⟩ := least_exterior_after_insert_lt hP E hCore hpP hpOutside
        (by decide : 0 < 25364273089539473407) (first_ge hb hpList) hCount hm he
        (by decide : 3 ≤ 23000000000000000000000) any_delta_lt (any_first_cap hb)
      exact ⟨q, hq, hUpper, fun h => (h hpClose).elim, hLeast, hFactors⟩
    · obtain ⟨q, hq, hUpper, hLeast, hFactors⟩ := least_exterior_after_insert_lt hP E hCore hpP hpOutside
        (by decide : 0 < 58922351164924629223) (far_first_ge hb hpList hpClose) hCount hm he
        (by decide : 3 ≤ 6700000000000000000000) far_delta_lt (far_first_cap hb)
      exact ⟨q, hq, hUpper.trans (by decide), fun _ => hUpper, hLeast, hFactors⟩
  obtain ⟨hqP, hqOutside⟩ := Finset.mem_sdiff.mp hq
  have hqC : q ∉ C := fun h => hqOutside (Finset.mem_insert_of_mem h)
  have hneq : q ≠ p := fun eq => hqOutside (Finset.mem_insert.mpr (Or.inl eq))
  exact ⟨p, hp, q, hq, lt_of_le_of_ne (hMin q (Finset.mem_sdiff.mpr ⟨hqP, hqC⟩)) hneq.symm,
    hpList, hUpper, hFar, hMin, hSecond, hFactors⟩

/-- The second exterior cutoff applies directly to the divisors of n in both profiles. -/
theorem second_exterior {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, p < q ∧ p ∈ leastPrimeCandidates b ∧
      q < 23000000000000000000000 ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → q < 6700000000000000000000) ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ q + 1 → r ∈ insert p C) := by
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
  obtain ⟨p, hp, q, hq, hpq, hList, hUpper, hFar, hFirst, hSecond, hFactors⟩ :=
    second_exterior_of_balance hP E hm4 he4 hb hCoreP
  refine ⟨p, hp, q, hq, hpq, hList, hUpper, ?_, hFirst, hSecond, hFactors⟩
  intro hAbsent
  have hpPrimeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  exact hFar (fun hc => hAbsent p hc (Nat.dvd_of_mem_primeFactors hpPrimeFactors))

end OMA.Erdos1052Z11SecondExteriorAfterCore45
