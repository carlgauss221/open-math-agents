import Erdos1052ElevenExponent382
import Erdos1052Z11Core45ElevenIndicesBelow97
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ElevenExponentCases

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11Core45ElevenIndicesBelow97 (fourteen_exterior_and_seed_bounds)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

-- This file reuses the certified exponent split at eb0bde43b0321b0ede8caf776a3489119f22c305.
-- The external dependency is linked in H1 desk note #632774.

/-- The certified split applies to the unitary perfect hypothesis of H1. -/
theorem eleven_cases_of_unitary_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm4 : padicValNat 2 n % 4 = 2) (h13 : ¬ 13 ∣ n) :
    n.factorization 11 = 382 ∨ n.factorization 11 = 386 ∨ 838 ≤ n.factorization 11 :=
  Erdos1052ElevenExponentExclusions.eleven_exponent_382_or_386_or_ge_838
    ⟨prod_eq_two_mul h,h.2⟩ hS he4 hm4 he6 h13

/-- With either 45-prime core, the established exterior cutoff rules out 13. -/
theorem core45_thirteen_not_dvd {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    ¬ 13 ∣ n := by
  intro h13
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have h13Prime : Nat.Prime 13 := by decide
  have h13Factors := Nat.mem_primeFactors.mpr ⟨h13Prime,h13,h.2.ne'⟩
  have h13P : 13 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,h13Factors⟩,by decide⟩
  have h13Out : ∀ b ∈ partners, 13 ∉ coreWith2179742219647188991 b := by
    decide +kernel
  exact (by decide : ¬ 25364273089539473407 ≤ (13 : ℕ))
    (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP 13 h13P (h13Out b hb)).1

/-- Combine the prime count, the binary bound, and the three possible eleven-exponent cases. -/
theorem fourteen_exterior_and_eleven_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    14 ≤ (P \ coreWith2179742219647188991 b).card ∧ 2406 ≤ padicValNat 2 n ∧
      (n.factorization 11 = 382 ∨ n.factorization 11 = 386 ∨ 838 ≤ n.factorization 11) := by
  obtain ⟨hCount,hm,he⟩ := fourteen_exterior_and_seed_bounds h hS hm4 he4 hb hCore
  exact ⟨hCount,hm,eleven_cases_of_unitary_perfect h hS (by omega) he4 hm4
    (core45_thirteen_not_dvd h hS hm4 he4 hb hCore)⟩

end OMA.Erdos1052Z11Core45ElevenExponentCases

#print axioms OMA.Erdos1052Z11Core45ElevenExponentCases.eleven_cases_of_unitary_perfect
#print axioms OMA.Erdos1052Z11Core45ElevenExponentCases.core45_thirteen_not_dvd
#print axioms OMA.Erdos1052Z11Core45ElevenExponentCases.fourteen_exterior_and_eleven_cases
