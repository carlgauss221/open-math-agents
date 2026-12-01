import Erdos1052Z11NearEighteenSeedPartition
import Erdos1052Z11NearMinimumSupport
import Erdos1052Z11SmallSeedPrimePacking
import Erdos1052Z11BinaryIndexSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEighteenSophieSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearMinimumSupport (available_factors_data)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff)
open OMA.Erdos1052Z11NearEighteenSeedPartition (core45_near_seed_partition_at_eighteen)
open OMA.Erdos1052Z11BinaryIndexSuccessor (core45_binary_not_dvd_of_small_successor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private two_le_support_card disjoint_support_of_coprime from Erdos1052Z11SmallSeedPrimePacking

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem core45_near_large_seed_successor_no_small_prime {n b c q r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hqPrime : q.Prime) (hqLarge : 10 ^ 45 < q)
    (hqSeed : q ∣ ((2 ^ padicValNat 2 n + 1) / 5) *
      ((1 + 11 ^ n.factorization 11) / 122))
    (hrPrime : r.Prime) (hrTwo : r ≠ 2) (hrEleven : r ≠ 11) (hrSmall : r < 907039141) :
    ¬ r ∣ q + 1 := by
  intro hrDvd
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let T := P \ C
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hqDvd : q ∣ ∏ p ∈ T, p :=
    hqSeed.trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  obtain ⟨p, hpT, hqp⟩ := (Prime.dvd_finsetProd_iff hqPrime.prime _).mp hqDvd
  have hpPrime := (hP p (Finset.mem_sdiff.mp hpT).1).1
  have hqT : q ∈ T := ((Nat.prime_dvd_prime_iff_eq hqPrime hpPrime).mp hqp).symm ▸ hpT
  obtain ⟨hqP, hqNotC⟩ := Finset.mem_sdiff.mp hqT
  have hcHi : c ≤ (10 : ℕ) ^ 45 := (by decide +kernel : ∀ a ∈ closePrimes, a ≤ 10 ^ 45) c hc
  have hqNotD : q ∉ D := by
    intro hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hqLarge.not_ge hcHi
    · exact hqNotC hq
  obtain ⟨_, hcTwo, hcEleven⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨hcTwo, Nat.mem_primeFactors.mpr ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩,
    by simpa only [Finset.mem_singleton] using hcEleven⟩
  have hDP : D ⊆ P := Finset.insert_subset hcP hCP
  obtain ⟨hSuccessor, _, hUnique, hFive, _, _, _, hSixtyOne⟩ :=
    facts hP (supported_eleven (e := n.factorization 11)) hBalance
  have hrNo11 : r ∉ ({11} : Finset ℕ) := by
    simpa only [Finset.mem_singleton] using hrEleven
  have hrP : r ∈ P := hSuccessor r hrPrime hrTwo hrNo11 q hqP hrDvd
  have hrC : r ∈ C := by
    by_contra hrNotC
    have hFloor := (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP r hrP hrNotC).1
    exact hrSmall.not_ge ((by decide : 907039141 ≤ 25364273089539473407).trans hFloor)
  obtain ⟨_, _, _, hCover, hFreeLower⟩ := available_factors_data hb hc
  rcases hCover r (Finset.mem_insert_of_mem hrC) with rfl | rfl | hrFree | ⟨z, hz, hzDvd⟩
  · exact hFive 5 (by decide) (by decide) (by decide) (five_dvd_binary_seed hm4) q hqP hrDvd
  · exact hSixtyOne 61 (by decide) (by decide) (by decide)
      (sixty_one_dvd_eleven_pow_add_one he4) q hqP hrDvd
  · exact hrSmall.not_ge (hFreeLower r hrFree)
  · have hqEq := hUnique r hrPrime hrTwo hrNo11 q hqP z (hDP hz) hrDvd hzDvd
    exact hqNotD (hqEq.symm ▸ hz)

/-- For a large binary divisor in a close profile, odd primes away from
11 smaller than the first available core factor cannot divide its successor. -/
theorem core45_near_large_binary_successor_no_small_prime {n b c q r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hqPrime : q.Prime) (hqLarge : 10 ^ 45 < q) (hqSeed : q ∣ 2 ^ padicValNat 2 n + 1)
    (hrPrime : r.Prime) (hrTwo : r ≠ 2) (hrEleven : r ≠ 11) (hrSmall : r < 907039141) :
    ¬ r ∣ q + 1 := by
  have hqNormalized : q ∣ (2 ^ padicValNat 2 n + 1) / 5 :=
    (binary_normalized_dvd_iff hm4 hqPrime ((by decide : 5 ≤ (10 : ℕ) ^ 45).trans_lt hqLarge)).mpr hqSeed
  exact core45_near_large_seed_successor_no_small_prime h hS hm4 he4 hb hCore hc hcD
    hqPrime hqLarge (hqNormalized.trans (dvd_mul_right _ _)) hrPrime hrTwo hrEleven hrSmall

/-- The same successor cutoff applies to a prime divisor of the normalized eleven seed. -/
theorem core45_near_large_eleven_successor_no_small_prime {n b c q r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hqPrime : q.Prime) (hqLarge : 10 ^ 45 < q) (hqSeed : q ∣ (1 + 11 ^ n.factorization 11) / 122)
    (hrPrime : r.Prime) (hrTwo : r ≠ 2) (hrEleven : r ≠ 11) (hrSmall : r < 907039141) :
    ¬ r ∣ q + 1 := by
  exact core45_near_large_seed_successor_no_small_prime h hS hm4 he4 hb hCore hc hcD
    hqPrime hqLarge (hqSeed.trans (dvd_mul_left _ _)) hrPrime hrTwo hrEleven hrSmall

/-- The Goldilocks prime is below the exterior floor and absent from either core. -/
theorem core45_binary_successor_no_goldilocks {n b q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hqPrime : q.Prime) (hqLarge : 10 ^ 45 < q) (hqSeed : q ∣ 2 ^ padicValNat 2 n + 1)
    (hGoldPrime : Nat.Prime 18446744069414584321) :
    ¬ (18446744069414584321 : ℕ) ∣ q + 1 := by
  intro hDvd
  let m := padicValNat 2 n
  let s := m / 2
  change m % 4 = 2 at hm4
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have hSeed : q ∣ 2 ^ (2 * s) + 1 := by rw [hmEq]; exact hqSeed
  have hqBound : 11 < q := (by decide : 11 ≤ (10 : ℕ) ^ 45).trans_lt hqLarge
  have hAbsent : ∀ b ∈ partners, 18446744069414584321 ∉ coreWith2179742219647188991 b := by
    decide +kernel
  have hForbidden := core45_binary_not_dvd_of_small_successor h hS hm4 he4 hb hCore
    hsOdd hqPrime (by omega) (by omega) hSeed hGoldPrime (by decide) (by decide) hDvd
    (by decide) (hAbsent b hb)
  exact hForbidden ⟨2, by omega⟩

private theorem prime_factors_of_two_prime_product {T : Finset ℕ} {A D : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hCard : T.card = 2)
    (hProd : A * D ∣ ∏ p ∈ T, p) (hALo : 1 < A) (hDLo : 1 < D) :
    A.Prime ∧ D.Prime := by
  let support := fun x : ℕ => T.filter (fun p => p ∣ x)
  have hADvd : A ∣ ∏ p ∈ T, p := (dvd_mul_right A D).trans hProd
  have hDDvd : D ∣ ∏ p ∈ T, p := (dvd_mul_left D A).trans hProd
  have support_pos {x : ℕ} (hx : 1 < x) (hDvd : x ∣ ∏ p ∈ T, p) : 0 < (support x).card := by
    have hEq : (∏ p ∈ support x, p) = x := prime_divisor_filter_product_eq hPrime hDvd
    by_contra! hEmpty
    have hZero : support x = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hZero, Finset.prod_empty] at hEq
    omega
  have hAPos := support_pos hALo hADvd
  have hDPos := support_pos hDLo hDDvd
  have hDisjoint : Disjoint (support A) (support D) :=
    disjoint_support_of_coprime hPrime (coprime_of_mul_dvd_prime_product hPrime hProd)
  have hSum : (support A).card + (support D).card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hDisjoint, ← hCard]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  constructor
  · by_contra hNot
    have hBoth : 2 ≤ (support A).card := two_le_support_card hPrime hADvd hALo hNot
    omega
  · by_contra hNot
    have hBoth : 2 ≤ (support D).card := two_le_support_card hPrime hDDvd hDLo hNot
    omega

/-- With four large nonseed primes, every nontrivial factorization of
the normalized binary seed is a pair of primes. -/
theorem core45_near_binary_factors_prime_of_four_large_nonseeds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → N.card = 4 →
      B.card = 2 ∧ ∀ {A D : ℕ}, A * D = X → 1 < A → 1 < D → A.Prime ∧ D.Prime := by
  intro P T G m e X B N hCount hN
  obtain ⟨_, _, _, hX, _, _, _, _, _, _, _, _, hFour⟩ :=
    core45_near_seed_partition_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  have hB : B.card = 2 := (hFour hN).1
  have hPrimeB (p : ℕ) (hp : p ∈ B) : p.Prime := by
    have hpP : p ∈ P :=
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).1
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
  refine ⟨hB, ?_⟩
  intro A D hAD hALo hDLo
  have hADProd : A * D ∣ ∏ p ∈ B, p := by rw [hAD, hX]
  exact prime_factors_of_two_prime_product hPrimeB hB hADProd hALo hDLo

#print axioms core45_near_large_binary_successor_no_small_prime
#print axioms core45_near_large_eleven_successor_no_small_prime
#print axioms core45_binary_successor_no_goldilocks
#print axioms core45_near_binary_factors_prime_of_four_large_nonseeds

end OMA.Erdos1052Z11NearEighteenSophieSupport
