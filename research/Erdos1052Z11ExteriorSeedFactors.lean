import Erdos1052Z11Core45SeedSmallOrders
import Erdos1052Z11Core45SeedCoreOrders
import Erdos1052Z11ExteriorSeedQuotients
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorSeedFactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders
  (binary_small_prime_not_dvd eleven_small_orders_not_dvd five_dvd_binary_seed
    sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11Core45SeedCoreOrders (binary_core_dvd_eq_five eleven_core_dvd_eq_sixtyone)
open OMA.Erdos1052Z11TwelveElevenBound (binary_eleven_seeds_dvd_simple_product)
open OMA.Erdos1052Z11ExteriorSeedQuotients
  (seed_quotients_dvd_exterior_product coprime_of_mul_dvd_prime_product
    distinct_prime_factors_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11Core45BinaryHalfPrimeDivisors
  (core45_binary_2426_and_half_prime_or_ge_2942738)
open OMA.Erdos1052Z11Core45ElevenIndicesBelow97 (fourteen_exterior_and_seed_bounds)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

/-- The only factors from the core are 5 in the binary seed and 61 in the odd eleven seed. -/
theorem core45_seed_core_factors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    ∀ p ∈ coreWith2179742219647188991 b,
      (p ∣ 2 ^ padicValNat 2 n + 1 ↔ p = 5) ∧
      (p ∣ (1 + 11 ^ n.factorization 11) / 2 ↔ p = 61) := by
  have hm3 : ¬ 3 ∣ padicValNat 2 n :=
    binary_small_prime_not_dvd h hS hm4 he4 hb hCore (by decide) (by decide) (by decide)
  have hm7 : ¬ 7 ∣ padicValNat 2 n :=
    binary_small_prime_not_dvd h hS hm4 he4 hb hCore (by decide) (by decide) (by decide)
  have he3 : ¬ 3 ∣ n.factorization 11 :=
    eleven_small_orders_not_dvd h hS hm4 he4 hb hCore (by decide)
  have he7 : ¬ 7 ∣ n.factorization 11 :=
    eleven_small_orders_not_dvd h hS hm4 he4 hb hCore (by decide)
  have he19 : ¬ 19 ∣ n.factorization 11 :=
    eleven_small_orders_not_dvd h hS hm4 he4 hb hCore (by decide)
  have heEven : n.factorization 11 % 2 = 0 := by omega
  have hEvenDvd : (1 + 11 ^ n.factorization 11) / 2 ∣ 1 + 11 ^ n.factorization 11 := by
    calc
      _ ∣ 2 * ((1 + 11 ^ n.factorization 11) / 2) := dvd_mul_left _ _
      _ = _ := (half_seed_spec heEven).1
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactors (hCore hp)
  refine ⟨⟨?_, fun hEq => hEq.symm ▸ five_dvd_binary_seed hm4⟩,
    ⟨?_, fun hEq => hEq.symm ▸ sixtyone_dvd_odd_eleven_seed he4⟩⟩
  · exact binary_core_dvd_eq_five hb hp hpPrime (by omega) hm3 hm7
  · intro hpF
    exact eleven_core_dvd_eq_sixtyone hb hp hpPrime heEven he3 he7 he19 (hpF.trans hEvenDvd)

/-- The two seed quotients are coprime and jointly divide the exterior product. -/
theorem core45_seed_quotients_dvd_exterior {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    X * Y ∣ (∏ p ∈ P \ C, p) ∧ Nat.Coprime X Y := by
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hMembers : ∀ b ∈ partners, 5 ∈ coreWith2179742219647188991 b ∧
      61 ∈ coreWith2179742219647188991 b := by decide +kernel
  obtain ⟨h5,h61⟩ := hMembers b hb
  have hOnly := core45_seed_core_factors h hS hm4 he4 hb hCore
  have hDvd := seed_quotients_dvd_exterior_product
    (fun p hp => (hP p hp).1) hCoreP h5 h61
    (five_dvd_binary_seed hm4) (sixtyone_dvd_odd_eleven_seed he4)
    (fun p hp => (hOnly p hp).1.mp) (fun p hp => (hOnly p hp).2.mp)
    (binary_eleven_seeds_dvd_simple_product E hm4 he4)
  rw [Nat.div_div_eq_div_mul] at hDvd
  exact ⟨hDvd, coprime_of_mul_dvd_prime_product
    (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1) hDvd⟩

/-- Both seeds contribute an exterior prime, and their contributions are disjoint. -/
theorem core45_distinct_exterior_seed_primes {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p ∣ (2 ^ padicValNat 2 n + 1) / 5 ∧
      q ∣ (1 + 11 ^ n.factorization 11) / 122 := by
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hm := (core45_binary_2426_and_half_prime_or_ge_2942738 h hS hm4 he4 hb hCore).1
  have he := (fourteen_exterior_and_seed_bounds h hS hm4 he4 hb hCore).2.2
  have hB := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 4 ≤ padicValNat 2 n)
  have hF := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (by omega : 3 ≤ n.factorization 11)
  norm_num at hB hF
  exact distinct_prime_factors_of_mul_dvd_prime_product
    (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1)
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1 (by omega) (by omega)

/-- A uniform cap on exterior primes gives a cap on the product of the two seed quotients. -/
private theorem exists_large_prime_of_quotient_product {T : Finset ℕ} {m e L K : ℕ}
    (hT : ∀ p ∈ T, Nat.Prime p) (hK : T.card ≤ K) (hL : 0 < L)
    (hDvd : ((2 ^ m + 1) / 5) * ((1 + 11 ^ e) / 122) ∣ ∏ p ∈ T, p)
    (hGrowth : L ^ K < ((2 ^ m + 1) / 5) * ((1 + 11 ^ e) / 122)) :
    ∃ p ∈ T, L < p := by
  by_contra! hAll
  have hPos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hT p hp).pos
  have hUpper : (∏ p ∈ T, p) ≤ L ^ K :=
    (Finset.prod_le_pow_card T id L fun p hp => hAll p hp).trans (Nat.pow_le_pow_right hL hK)
  exact hGrowth.not_ge ((Nat.le_of_dvd hPos hDvd).trans hUpper)

set_option exponentiation.threshold 2500 in
private theorem quotient_product_gt_66 {m e : ℕ} (hm : 2426 ≤ m) (he : 194 ≤ e) :
    (10 ^ 66 : ℕ) ^ 14 < ((2 ^ m + 1) / 5) * ((1 + 11 ^ e) / 122) := by
  have hBinary : (2 ^ 2426 + 1) / 5 ≤ (2 ^ m + 1) / 5 :=
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hm) 1)
  have hEleven : (1 + 11 ^ 194) / 122 ≤ (1 + 11 ^ e) / 122 :=
    Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he) 1)
  exact lt_of_lt_of_le (by decide +kernel :
    (10 ^ 66 : ℕ) ^ 14 < ((2 ^ 2426 + 1) / 5) * ((1 + 11 ^ 194) / 122))
    (Nat.mul_le_mul hBinary hEleven)

/-- With at most fourteen exterior primes, at least one exceeds 10^66. -/
theorem core45_large_exterior_at_fourteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → ∃ p ∈ T, 10 ^ 66 < p := by
  dsimp only
  intro hCount
  have hm := (core45_binary_2426_and_half_prime_or_ge_2942738 h hS hm4 he4 hb hCore).1
  have he := (fourteen_exterior_and_seed_bounds h hS hm4 he4 hb hCore).2.2
  have hDvd := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  refine exists_large_prime_of_quotient_product (fun p hp => ?_) hCount (by decide)
    hDvd (quotient_product_gt_66 hm he)
  exact Nat.prime_of_mem_primeFactors
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2

end OMA.Erdos1052Z11ExteriorSeedFactors
