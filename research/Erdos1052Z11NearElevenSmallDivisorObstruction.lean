import Erdos1052Z11NearNoSmallPrimeSeeds
import Erdos1052Z11NearElevenSmallDivisorCheck

namespace OMA.Erdos1052Z11NearElevenSmallDivisorObstruction

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearNoSmallPrimeSeeds (core45_near_no_small_prime_seed_at_twenty)
open OMA.Erdos1052Z11NearElevenSmallDivisorCheck
  (elevenSmallDivisorRowCheck eleven_small_divisor_of_row_check)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem not_dvd_large_prime_product {G : Finset ℕ} {d : ℕ}
    (hPrime : ∀ p ∈ G, p.Prime ∧ 10 ^ 45 < p) (hd : 1 < d) (hdHi : d ≤ 10 ^ 45) :
    ¬ d ∣ ∏ p ∈ G, p := by
  intro hDvd
  have hMinPrime : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hMinDvd : d.minFac ∣ d := Nat.minFac_dvd d
  obtain ⟨p,hpG,hpDvd⟩ :=
    (Prime.dvd_finsetProd_iff hMinPrime.prime _).mp (hMinDvd.trans hDvd)
  obtain ⟨hpPrime,hpLarge⟩ := hPrime p hpG
  have hEq := (Nat.prime_dvd_prime_iff_eq hMinPrime hpPrime).mp hpDvd
  have hMinSmall := (Nat.le_of_dvd (by omega) hMinDvd).trans hdHi
  rw [hEq] at hMinSmall
  exact hpLarge.not_ge hMinSmall

/-- Both normalized seeds are free of nontrivial divisors at most the exterior cutoff. -/
theorem core45_near_no_small_nontrivial_seed_divisor_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 20 → G.card = 9 → ∀ d : ℕ, 1 < d → d ≤ 10 ^ 45 →
      ¬ d ∣ X ∧ ¬ d ∣ Y := by
  intro P T G X Y hCount hNine d hdLo hdHi
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime ∧ 10 ^ 45 < p := by
    obtain ⟨hpT,hpLarge⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)),hpLarge⟩
  obtain ⟨_,hX,hY⟩ :=
    core45_near_no_small_prime_seed_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine
  change (∏ p ∈ G.filter (fun p => p ∣ X), p) = X at hX
  change (∏ p ∈ G.filter (fun p => p ∣ Y), p) = Y at hY
  rw [← hX,← hY]
  exact ⟨not_dvd_large_prime_product (fun p hp => hPrime p (Finset.mem_of_mem_filter _ hp)) hdLo hdHi,
    not_dvd_large_prime_product (fun p hp => hPrime p (Finset.mem_of_mem_filter _ hp)) hdLo hdHi⟩

/-- A checked small factor excludes a half-index independently of the number
of large factors of the eleven seed. -/
theorem core45_near_eleven_half_not_of_small_divisor_row {n b c t q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 9 → elevenSmallDivisorRowCheck (t,q) = true → e / 2 ≠ t := by
  intro P T G e hCount hNine hCheck ht
  change e % 4 = 2 at he4
  have hEven : 2 * t = e := by omega
  have htOdd : Odd t := Nat.odd_iff.mpr (by omega)
  obtain ⟨hqLo,hqHi,hqDvd⟩ := eleven_small_divisor_of_row_check hCheck htOdd
  have hNo := core45_near_no_small_nontrivial_seed_divisor_at_twenty
    h hS hm4 he4 hb hCore hc hcD hCount hNine q hqLo hqHi
  rw [hEven] at hqDvd
  exact hNo.2 hqDvd

#print axioms core45_near_no_small_nontrivial_seed_divisor_at_twenty
#print axioms core45_near_eleven_half_not_of_small_divisor_row

end OMA.Erdos1052Z11NearElevenSmallDivisorObstruction
