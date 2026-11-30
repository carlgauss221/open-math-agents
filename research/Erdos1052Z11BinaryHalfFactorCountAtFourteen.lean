import Erdos1052Z11LargeNonseedAtFourteen
import Erdos1052Z11BinarySeedQuotientChain
import Erdos1052Z11SeparateLargeListFactors

namespace OMA.Erdos1052Z11BinaryHalfFactorCountAtFourteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_half_prime_ge_2503)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11LargeNonseedAtFourteen (core45_large_nonseed_at_fourteen)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11CloseSixSmallExteriors (close_six_small_exteriors)
open OMA.Erdos1052Z11BinarySeedQuotientChain (binary_seed_quotient_chain)
open OMA.Erdos1052Z11SeparateLargeListFactors (separate_large_list_factors)

set_option maxRecDepth 13000
set_option maxHeartbeats 4500000

/-- Each prime factor of half the binary exponent, counted with multiplicity,
requires a separate exterior divisor of the binary seed above `10 ^ 107`. -/
theorem core45_binary_half_large_exterior_factors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    T.card ≤ 14 →
    ∃ V ⊆ T, V.card = (m / 2).primeFactorsList.length ∧
      ∀ p ∈ V, p ∣ (2 ^ m + 1) / 5 ∧ 10 ^ 107 < p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let A := (m / 2).primeFactorsList
  change T.card ≤ 14 → _
  intro hCount
  have hA (q : ℕ) (hq : q ∈ A) : Odd q ∧ 2503 ≤ q := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hq
    have hLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hPrime
      (Nat.dvd_of_mem_primeFactorsList hq)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLo⟩
  obtain ⟨D, hLen, hLarge, hProduct⟩ := binary_seed_quotient_chain hA
  have hmHalf : m / 2 ≠ 0 := by dsimp [m]; omega
  have hmExp : 2 * A.prod = m := by
    rw [show A.prod = m / 2 from Nat.prod_primeFactorsList hmHalf]
    dsimp [m]
    omega
  have hD : (2 ^ m + 1) / 5 = D.prod := by
    rw [← hmExp, hProduct]
    exact Nat.mul_div_cancel_left _ (by decide)
  have hXY := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hX : (2 ^ m + 1) / 5 ∣ ∏ p ∈ T, p := (dvd_mul_right _ _).trans hXY
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  obtain ⟨V, hV, hCard, hVInfo⟩ :=
    separate_large_list_factors (D := D) (K := 14) (L := 10 ^ 107)
      hPrime hCount (by decide) hLarge (hD ▸ hX)
  exact ⟨V, hV, hCard.trans hLen, fun p hp => ⟨hD.symm ▸ (hVInfo p hp).1, (hVInfo p hp).2⟩⟩

private theorem card_of_small_and_binary_with_two_more {T U V : Finset ℕ} {q r : ℕ}
    (hCount : T.card ≤ 14) (hU : U ⊆ T) (hV : V ⊆ T) (hDisjoint : Disjoint U V)
    (hqT : q ∈ T) (hrT : r ∈ T) (hrq : r ≠ q)
    (hqU : q ∉ U) (hqV : q ∉ V) (hrU : r ∉ U) (hrV : r ∉ V) :
    U.card + V.card + 2 ≤ 14 := by
  have hSub : insert r (insert q (U ∪ V)) ⊆ T :=
    Finset.insert_subset hrT (Finset.insert_subset hqT (Finset.union_subset hU hV))
  have hqNo : q ∉ U ∪ V := by simp [hqU, hqV]
  have hrNo : r ∉ insert q (U ∪ V) := by simp [hrq, hrU, hrV]
  have hSize := (Finset.card_le_card hSub).trans hCount
  rw [Finset.card_insert_of_notMem hrNo, Finset.card_insert_of_notMem hqNo,
    Finset.card_union_of_disjoint hDisjoint] at hSize
  exact hSize

/-- The small exterior primes, large binary seed primes, eleven seed divisor and
nonseed prime occupy disjoint places among the exteriors. -/
theorem core45_small_and_large_binary_families_card_at_fourteen {n b : ℕ} {U V : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let X := (2 ^ padicValNat 2 n + 1) / 5
    T.card ≤ 14 → V ⊆ T → (∀ p ∈ V, p ∣ X ∧ 10 ^ 107 < p) →
    U ⊆ T → (∀ p ∈ U, p < 10 ^ 39) → U.card + V.card + 2 ≤ 14 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  change T.card ≤ 14 → V ⊆ T → (∀ p ∈ V, p ∣ X ∧ _) → U ⊆ T → _
  intro hCount hV hVFact hU hSmall
  obtain ⟨_, _, q, hq, r, hr, _, _, hrq, _, hqY, _, hqLarge, hrNoB, _, _, hrLarge, _, _⟩ :=
    core45_large_nonseed_at_fourteen h hS hm4 he4 hb hCore he382 hCount
  have hCoprime : X.Coprime Y :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hqPrime : q.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1)).1
  have hqV : q ∉ V := fun hqV =>
    (hqPrime.coprime_iff_not_dvd.mp
      (hCoprime.coprime_dvd_left (hVFact q hqV).1)) hqY
  have hrV : r ∉ V := fun hrV =>
    hrNoB ((hVFact r hrV).1.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hDisjoint : Disjoint U V := Finset.disjoint_left.mpr fun p hpU hpV =>
    (hSmall p hpU).not_ge ((by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 107).trans
      (hVFact p hpV).2.le)
  have hqU : q ∉ U := fun hqU => (hSmall q hqU).not_ge hqLarge.le
  have hrU : r ∉ U := fun hrU => (hSmall r hrU).not_ge
    ((by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 208).trans hrLarge.le)
  exact card_of_small_and_binary_with_two_more hCount hU hV hDisjoint
    hq hr hrq hqU hqV hrU hrV

/-- The known small primes, the eleven-seed divisor and the nonseed prime
leave at most six places for large binary seed divisors, or three in a far profile. -/
theorem core45_large_binary_family_card_at_fourteen {n b : ℕ} {V : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let X := (2 ^ padicValNat 2 n + 1) / 5
    T.card ≤ 14 → V ⊆ T → (∀ p ∈ V, p ∣ X ∧ 10 ^ 107 < p) →
    V.card ≤ 6 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → V.card ≤ 3) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 14 → _ → _ → V.card ≤ 6 ∧ _
  intro hCount hV hVFact
  have hSmallBound (U : Finset ℕ) (hU : U ⊆ T) (hSmall : ∀ p ∈ U, p < 10 ^ 39) :
      U.card + V.card + 2 ≤ 14 :=
    core45_small_and_large_binary_families_card_at_fourteen h hS hm4 he4 hb hCore he382
      hCount hV hVFact hU hSmall
  have farBound (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : V.card ≤ 3 := by
    obtain ⟨U, hU, hCard, hUSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
    have hSize := hSmallBound U hU fun p hp => (hUSmall p hp).trans_le (by decide)
    rw [hCard] at hSize
    omega
  refine ⟨?_, farBound⟩
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨U, hU, hCard, _, hUSmall⟩ := close_six_small_exteriors h hS hm4 he4 hb hCore hc hcD
    have hSize := hSmallBound U hU fun p hp => (hUSmall p hp).trans_le (by decide)
    rw [hCard] at hSize
    omega
  · exact (farBound fun c hc hcD => hNear ⟨c, hc, hcD⟩).trans (by decide)

/-- The binary half-exponent has at most six prime factors with multiplicity
in the fourteen-exterior window, and at most three without a close prime. -/
theorem core45_binary_half_factor_count_at_fourteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let A := (padicValNat 2 n / 2).primeFactorsList
    T.card ≤ 14 → A.length ≤ 6 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → A.length ≤ 3) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 14 → _
  intro hCount
  obtain ⟨V, hV, hCard, hFact⟩ :=
    core45_binary_half_large_exterior_factors h hS hm4 he4 hb hCore hCount
  have hBound := core45_large_binary_family_card_at_fourteen h hS hm4 he4 hb hCore he382
    hCount hV hFact
  simpa only [hCard] using hBound

end OMA.Erdos1052Z11BinaryHalfFactorCountAtFourteen
