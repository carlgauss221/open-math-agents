import Erdos1052Z11ElevenHalf521Obstruction
import Erdos1052Z11ElevenHalf613Obstruction
import Erdos1052Z11ElevenHalf641Obstruction
import Erdos1052Z11ElevenHalf827Obstruction
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenHalfSmallChainDivisors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1900

section
open private first_prime second_prime first_seed_divisor
  from Erdos1052Z11ElevenHalf521Obstruction

private theorem chain_521_certificates :
    Nat.Prime 193054384921066245192001 ∧ Nat.Prime 96527192460533122596001 ∧
      (193054384921066245192001 : ℕ) ∣ (1 + 11 ^ (2 * 521 : ℕ)) / 122 :=
  ⟨first_prime, second_prime, first_seed_divisor⟩
end

open private prime_10275206109934819652869 prime_1027520610993481965287 prime_1157117805172840051
  from Erdos1052Z11ElevenHalf613Obstruction

section
open private first_seed_divisor from Erdos1052Z11ElevenHalf613Obstruction

private theorem seed_613_certificate :
    (10275206109934819652869 : ℕ) ∣ (1 + 11 ^ (2 * 613 : ℕ)) / 122 :=
  first_seed_divisor
end

section
open private seed_prime seed_divisibility from Erdos1052Z11ElevenHalf641Obstruction

private theorem chain_641_certificates :
    Nat.Prime 431820222694237028777054473429 ∧
      (431820222694237028777054473429 : ℕ) ∣ (1 + 11 ^ (2 * 641 : ℕ)) / 122 :=
  ⟨seed_prime, seed_divisibility⟩
end

section
open private seed_prime seed_divisibility from Erdos1052Z11ElevenHalf827Obstruction

private theorem chain_827_certificates :
    Nat.Prime 7845623506862214168509 ∧
      (7845623506862214168509 : ℕ) ∣ (1 + 11 ^ (2 * 827 : ℕ)) / 122 :=
  ⟨seed_prime, seed_divisibility⟩
end

/-- Each certified successor chain contradicts the exterior floor whenever
its initial half-index divides the actual half-exponent. -/
theorem core45_exclude_small_chain_half_divisors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let t := n.factorization 11 / 2
    (¬ 521 ∣ t) ∧ (¬ 613 ∣ t) ∧ (¬ 641 ∣ t) ∧ (¬ 827 ∣ t) := by
  intro t
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hY : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have he : 2 * t = n.factorization 11 := by dsimp only [t]; omega
  have hMember {d p : ℕ} (hd : d ∣ t) (hOdd : Odd d) (hp : p.Prime)
      (hShort : p ∣ (1 + 11 ^ (2 * d)) / 122) (hBase : 122 ∣ 1 + 11 ^ (2 * d)) : p ∈ P := by
    have hdE : d ∣ n.factorization 11 := he ▸ hd.mul_left 2
    have hRaw : 1 + (11 : ℕ) ^ (2 * d) ∣ 1 + 11 ^ n.factorization 11 := by
      simpa only [Nat.add_comm 1] using pow_add_one_dvd_of_odd_index (a := 11) he4 hOdd hdE
    have hpY : p ∣ Y := hShort.trans (Nat.div_dvd_div hBase hRaw)
    exact (Finset.mem_sdiff.mp (mem_of_prime_dvd_prime_product hT hp (hpY.trans hY))).1
  have hClosure := (facts hP (supported_eleven (e := n.factorization 11)) E).1
  let forbidden : Finset ℕ := {487, 1157117805172840051, 79, 63311}
  have hOutside : ∀ b ∈ partners, ∀ p ∈ forbidden, p ∉ coreWith2179742219647188991 b := by
    decide +kernel
  have hLow : ∀ p ∈ forbidden, p < 25364273089539473407 := by decide +kernel
  have hContradiction {p : ℕ} (hp : p ∈ P) (hBad : p ∈ forbidden) : False :=
    (hLow p hBad).not_ge
      (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP p hp (hOutside b hb p hBad)).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hD
    obtain ⟨hFirst, hSecond, hSeed⟩ := chain_521_certificates
    have hFirstP := hMember hD (by decide) hFirst hSeed (by decide +kernel)
    have hSecondP := hClosure _ hSecond (by decide) (by decide) _ hFirstP (by decide +kernel)
    have hThirdP := hClosure 487 (by norm_num) (by decide) (by decide) _ hSecondP (by decide)
    exact hContradiction hThirdP (by decide)
  · intro hD
    have hFirstP := hMember hD (by decide) prime_10275206109934819652869 seed_613_certificate
      (by decide +kernel)
    have hSecondP := hClosure _ prime_1027520610993481965287 (by decide) (by decide) _ hFirstP
      (by decide +kernel)
    have hThirdP := hClosure _ prime_1157117805172840051 (by decide) (by decide) _ hSecondP
      (by decide +kernel)
    exact hContradiction hThirdP (by decide)
  · intro hD
    obtain ⟨hPrime, hSeed⟩ := chain_641_certificates
    have hSeedP := hMember hD (by decide) hPrime hSeed (by decide +kernel)
    have h79P := hClosure 79 (by norm_num) (by decide) (by decide) _ hSeedP (by decide +kernel)
    exact hContradiction h79P (by decide)
  · intro hD
    obtain ⟨hPrime, hSeed⟩ := chain_827_certificates
    have hSeedP := hMember hD (by decide) hPrime hSeed (by decide +kernel)
    have h63311P := hClosure 63311 (by norm_num) (by decide) (by decide) _ hSeedP (by decide +kernel)
    exact hContradiction h63311P (by decide)

#print axioms core45_exclude_small_chain_half_divisors

end OMA.Erdos1052Z11ElevenHalfSmallChainDivisors
