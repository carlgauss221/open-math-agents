import Erdos1052Z11ExactSixExteriorBinary
import Erdos1052Z11ExactSixSeedSieve
import Erdos1052Z11BinarySeedDvd
import Erdos1052Z11SeedGcdCancellation
import Erdos1052Z11SixExteriorPrimesAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeExactSixExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExactSixExteriorBinary (exact_six_exterior_binary_with_known_primes)
open OMA.Erdos1052Z11ExactSixSeedSieve (sixSeedAllowed sixSeedProduct sixSeedRemainder six_seed_remainder_composite)
open OMA.Erdos1052Z11BinarySeedDvd (binary_seed_dvd_simple_product)
open OMA.Erdos1052Z11SeedGcdCancellation (prime_div_gcd_of_dvd_mul)
open OMA.Erdos1052Z11SixExteriorPrimesAfterCore45 (six_exterior_primes)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open OMA.Erdos1052Z11OutsideCountLowerBinary (binary_ge_card_after_core45)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 19000
set_option maxHeartbeats 6500000

/-- With six exterior primes the binary seed would need a prime residual,
but the finite exponent interval admits only composite residuals. -/
theorem no_exact_six_exterior {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (P \ C).card ≠ 6 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  let m := padicValNat 2 n
  change (P \ C).card ≠ 6
  intro hSix
  obtain ⟨hKnown, hmHi, _⟩ := exact_six_exterior_binary_with_known_primes h hS hm4 he4 hb hCore hAbsent hSix
  obtain ⟨u, huP, hSub⟩ := hKnown
  change P ⊆ insert u (sixSeedAllowed b) at hSub
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hLower := binary_ge_card_after_core45 hP E hm4 he4 hb hCoreP
  change 379 + (P \ C).card ≤ padicValNat 2 n at hLower
  have hmLo : 386 ≤ m := by
    change 386 ≤ padicValNat 2 n
    omega
  have hSeed : (2 ^ m + 1) ∣ ∏ x ∈ P, x := binary_seed_dvd_simple_product E hm4
  have hDiv : (∏ x ∈ P, x) ∣ ∏ x ∈ insert u (sixSeedAllowed b), x :=
    Finset.prod_dvd_prod_of_subset _ _ id hSub
  have hMul : (∏ x ∈ insert u (sixSeedAllowed b), x) ∣ sixSeedProduct b * u := by
    unfold sixSeedProduct
    by_cases hu : u ∈ sixSeedAllowed b
    · rw [Finset.insert_eq_of_mem hu]
      exact dvd_mul_right _ _
    · rw [Finset.prod_insert hu, Nat.mul_comm u]
  have hR := six_seed_remainder_composite hb hmLo hmHi hm4
  have hPrime : (sixSeedRemainder b m).Prime :=
    prime_div_gcd_of_dvd_mul (by positivity) (hSeed.trans (hDiv.trans hMul)) (hP u huP).1 hR.1
  exact hR.2 hPrime

/-- The two far profiles need at least eight exterior primes. -/
theorem eight_exterior_primes {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    8 ≤ (P \ C).card ∧ 390 ≤ padicValNat 2 n := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hCoreCard : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45 := by decide +kernel
  have hC : C.card = 45 := hCoreCard b hb
  have hSum : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCoreP
  have hOdd : P.card % 2 = 1 := card_odd_of_balance hP E hm4 he4
  obtain ⟨hSix, hBinary⟩ := six_exterior_primes h hS hm4 he4 hb hCore hAbsent
  change 6 ≤ (P \ C).card at hSix
  change 379 + (P \ C).card ≤ padicValNat 2 n at hBinary
  have hNo : (P \ C).card ≠ 6 := no_exact_six_exterior h hS hm4 he4 hb hCore hAbsent
  have hEight : 8 ≤ (P \ C).card := by omega
  exact ⟨hEight, by omega⟩

end OMA.Erdos1052Z11ExcludeExactSixExterior
