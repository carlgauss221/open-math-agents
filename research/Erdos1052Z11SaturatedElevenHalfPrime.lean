import Erdos1052Z11SaturatedElevenSupport
import Erdos1052Z11CompositeElevenHalfFactors

namespace OMA.Erdos1052Z11SaturatedElevenHalfPrime

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryHalfFactorCountAtFourteen (core45_binary_half_factor_count_at_fourteen)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11CloseSixSmallExteriors (close_six_small_exteriors)
open OMA.Erdos1052Z11SaturatedElevenSupport (core45_saturated_eleven_support)
open OMA.Erdos1052Z11CompositeElevenHalfFactors (composite_eleven_half_seed_factors)

set_option maxRecDepth 13000
set_option maxHeartbeats 4500000

private theorem two_large_factors_impossible_with_one_prime {U : Finset ℕ} {q A B : ℕ}
    (hU : ∀ p ∈ U, p.Prime) (hq : q.Prime) (hqU : q ∉ U)
    (hAB : A * B ∣ ∏ p ∈ insert q U, p)
    (hA : (∏ p ∈ U, p) < A) (hB : (∏ p ∈ U, p) < B) : False := by
  have hQ (D : ℕ) (hD : D ∣ A * B) (hLarge : (∏ p ∈ U, p) < D) : q ∣ D := by
    by_contra hNot
    have hCo : D.Coprime q := (hq.coprime_iff_not_dvd.mpr hNot).symm
    have hDiv := hD.trans hAB
    rw [Finset.prod_insert hqU] at hDiv
    exact hLarge.not_ge (Nat.le_of_dvd (Finset.prod_pos fun p hp => (hU p hp).pos)
      (hCo.dvd_of_dvd_mul_left hDiv))
  have hqA := hQ A (dvd_mul_right A B) hA
  have hqB := hQ B (dvd_mul_left B A) hB
  have hAll (p : ℕ) (hp : p ∈ insert q U) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hq
    · exact hU p hp
  have hCo := coprime_of_mul_dvd_prime_product hAll hAB
  exact (hq.coprime_iff_not_dvd.mp (hCo.coprime_dvd_left hqA)) hqB

private theorem eleven_half_prime_of_saturated_prefix {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11)
    (hLow : ∀ p : ℕ, p.Prime → p ∣ n.factorization 11 / 2 → 191 ≤ p) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → U ⊆ T → U.card + (padicValNat 2 n / 2).primeFactorsList.length + 2 = 14 →
    (∀ p ∈ U, p < 10 ^ 39) → (∏ p ∈ U, p) ≤ 10 ^ 264 →
    (n.factorization 11 / 2).Prime := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 14 → U ⊆ T → _
  intro hCount hU hSize hSmall hProd
  by_contra hNonprime
  obtain ⟨q, hq, hqU, _, hY⟩ :=
    core45_saturated_eleven_support h hS hm4 he4 hb hCore he382 hCount hU hSize hSmall
  obtain ⟨A, B, hAB, hA, hB⟩ := composite_eleven_half_seed_factors he382 he4 hLow hNonprime
  have hTPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  rw [hAB] at hY
  exact two_large_factors_impossible_with_one_prime (fun p hp => hTPrime p (hU hp))
    (hTPrime q hq) hqU hY (hProd.trans_lt hA) (hProd.trans_lt hB)

/-- At an extremal binary factor count, two factors of the eleven half-exponent
would need two distinct exterior primes beyond the small prefix. -/
theorem core45_saturated_requires_prime_eleven_half_of_prime_index_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11)
    (hLow : ∀ p : ℕ, p.Prime → p ∣ n.factorization 11 / 2 → 191 ≤ p) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let k := (padicValNat 2 n / 2).primeFactorsList.length
    T.card ≤ 14 → (k = 6 ∨ ((∀ c ∈ closePrimes, ¬ c ∣ n) ∧ k = 3)) →
    (n.factorization 11 / 2).Prime := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let k := (padicValNat 2 n / 2).primeFactorsList.length
  change T.card ≤ 14 → (k = 6 ∨ ((∀ c ∈ closePrimes, ¬ c ∣ n) ∧ k = 3)) → _
  intro hCount hCase
  rcases hCase with hSix | ⟨hAbsent, hThree⟩
  · have hNear : ∃ c ∈ closePrimes, c ∣ n := by
      by_contra hNo
      have hFar := (core45_binary_half_factor_count_at_fourteen h hS hm4 he4 hb hCore he382 hCount).2
        (fun c hc hcD => hNo ⟨c, hc, hcD⟩)
      change k ≤ 3 at hFar
      omega
    obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨U, hU, hCard, _, hSmall⟩ := close_six_small_exteriors h hS hm4 he4 hb hCore hc hcD
    have hProd : (∏ p ∈ U, p) ≤ 10 ^ 264 := by
      calc
        _ ≤ (22 * 10 ^ 26) ^ U.card := Finset.prod_le_pow_card U id _ fun p hp => (hSmall p hp).le
        _ ≤ _ := by rw [hCard]; decide +kernel
    exact eleven_half_prime_of_saturated_prefix h hS hm4 he4 hb hCore he382 hLow hCount hU
      (by change U.card + k + 2 = 14; omega)
      (fun p hp => (hSmall p hp).trans_le (by decide)) hProd
  · obtain ⟨U, hU, hCard, hSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
    have hProd : (∏ p ∈ U, p) ≤ 10 ^ 264 := by
      calc
        _ ≤ 180000000000000000000000000000 ^ U.card :=
          Finset.prod_le_pow_card U id _ fun p hp => (hSmall p hp).le
        _ ≤ _ := by rw [hCard]; decide +kernel
    exact eleven_half_prime_of_saturated_prefix h hS hm4 he4 hb hCore he382 hLow hCount hU
      (by change U.card + k + 2 = 14; omega)
      (fun p hp => (hSmall p hp).trans_le (by decide)) hProd

end OMA.Erdos1052Z11SaturatedElevenHalfPrime
