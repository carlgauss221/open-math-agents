import Erdos1052Z11SecondExteriorAfterCore45
import Erdos1052Z11SuppliesFirstShape
import Erdos1052Z11SuppliesFirstSieve

namespace OMA.Erdos1052Z11SecondSuppliesFirstAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondExteriorAfterCore45 (second_exterior_of_balance)
open OMA.Erdos1052Z11SuppliesFirstShape (supplies_first_shape)
open OMA.Erdos1052Z11SuppliesFirstSieve (pairCandidates pair_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- The ordered first two exterior primes when both close primes are absent.
If the second prime supplies the first, both values are determined. -/
theorem far_second_cases_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hAbsent : ∀ c ∈ closePrimes, c ∉ P) :
    let C := coreWith2179742219647188991 b
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, p < q ∧ p ∈ farCandidates b ∧
      q < 6700000000000000000000 ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ q + 1 → r ∈ insert p C) ∧
      (p ∣ q + 1 → p = 574669824898593973831 ∧ q = 1149339649797187947661) := by
  obtain ⟨p, hp, q, hq, hpq, hpList, _, hFarBound, hFirst, hSecond, hFactors⟩ :=
    second_exterior_of_balance hP E hm4 he4 hb hCore
  have hpP := (Finset.mem_sdiff.mp hp).1
  have hpFar : p ∉ closePrimes := fun h => hAbsent p h hpP
  have hList := (Finset.mem_union.mp (show p ∈ closePrimes ∪ farCandidates b from hpList)).resolve_left hpFar
  have hUpper := hFarBound hpFar
  refine ⟨p, hp, q, hq, hpq, hList, hUpper, hFirst, hSecond, hFactors, ?_⟩
  intro hDiv
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨a, j, haLo, haHi, hj, hEq⟩ :=
    supplies_first_shape hP E hm4 he4 hb hCore hpP hList hqP hqOut hFactors hUpper hDiv
  simpa [pairCandidates] using pair_cases hb hList (hP q hqP).1 haLo haHi hj hEq hpq hUpper

/-- The classification of the supplying pair holds for the two least exterior simple divisors of n. -/
theorem far_second_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, p < q ∧ p ∈ farCandidates b ∧
      q < 6700000000000000000000 ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ q + 1 → r ∈ insert p C) ∧
      (p ∣ q + 1 → p = 574669824898593973831 ∧ q = 1149339649797187947661) := by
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
  exact far_second_cases_of_balance hP E hm4 he4 hb hCoreP hAbsentP

end OMA.Erdos1052Z11SecondSuppliesFirstAfterCore45
