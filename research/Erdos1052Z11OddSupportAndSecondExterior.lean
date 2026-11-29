import Erdos1052Z11LeastPrimeCandidatesAfterCore45
import Erdos1052ModThreeSupportParity
import Erdos1052SecondOutsideOddCore

namespace OMA.Erdos1052Z11OddSupportAndSecondExterior

open scoped BigOperators
open OMA.Erdos1052ModThreeSupportParity (odd_card_of_balance_mod_three)
open OMA.Erdos1052SecondOutsideOddCore (exists_second_of_odd_card)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11LeastPrimeCandidatesAfterCore45 (leastPrimeCandidates least_prime_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

/-- The supplier rule for 3 fixes the parity of the simple prime count. -/
theorem card_odd_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) : P.card % 2 = 1 := by
  obtain ⟨h3, h5, _, hSourceThree⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  have hMod : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := by
    intro p hp hp3 hp5
    have hNotZero : p % 3 ≠ 0 := by
      intro hz
      have hPThree := Nat.dvd_of_mod_eq_zero hz
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hPThree).symm
    have hNotTwo : p % 3 ≠ 2 := by
      intro ht
      have hD : 3 ∣ p + 1 := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, ht]
      exact hp5 (hSourceThree p hp hD)
    omega
  exact odd_card_of_balance_mod_three (by omega) (by omega) h3 h5 hMod E

/-- The total number of simple odd prime divisors of n is odd in this branch. -/
theorem simple_support_card_odd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2) :
    ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))).card % 2 = 1 := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact card_odd_of_balance hP E hm4 he4

/-- Each of the 45-prime cores requires a second exterior prime larger than its least one. -/
theorem two_exterior_primes {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ C, p < q ∧ p ∈ leastPrimeCandidates b ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ ∀ c ∈ closePrimes, c ∣ n → p = c := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hCoreData : ∀ b ∈ partners,
      2 ∉ coreWith2179742219647188991 b ∧ 11 ∉ coreWith2179742219647188991 b ∧
        (coreWith2179742219647188991 b).card = 45 := by decide +kernel
  obtain ⟨hNo2, hNo11, hCount⟩ := hCoreData b hb
  have hCoreP : C ⊆ P := by
    intro r hr
    have hr2 : r ≠ 2 := fun eq => hNo2 (eq ▸ hr)
    have hr11 : r ≠ 11 := fun eq => hNo11 (eq ▸ hr)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr2, hCore hr⟩, by simpa using hr11⟩
  have hCParity : C.card % 2 = 1 := by
    change (coreWith2179742219647188991 b).card % 2 = 1
    rw [hCount]
  obtain ⟨p, hp, hList, hMin, hClose⟩ := least_prime_cases h hS hm4 he4 hb hCore
  obtain ⟨q, hq, hpq⟩ := exists_second_of_odd_card hCoreP (simple_support_card_odd h hS hm4 he4)
    hCParity hp hMin
  exact ⟨p, hp, q, hq, hpq, hList, hMin, hClose⟩

end OMA.Erdos1052Z11OddSupportAndSecondExterior
