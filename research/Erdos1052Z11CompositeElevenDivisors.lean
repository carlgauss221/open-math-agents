import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11SevenLargeIndexCasesAtTwenty
import Erdos1052OddIndexPowerDivisibility

namespace OMA.Erdos1052Z11CompositeElevenDivisors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11SevenLargeIndexCasesAtTwenty (core45_seven_large_at_twenty_index_cases)
open OMA.Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty (sevenLargeElevenPrimeIndicesAtTwenty)

open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 80000

private theorem exclude_half_index_of_seed_divisor {n b t p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (htOdd : Odd t) (hp : 1 < p) (hpSmall : p < 25364273089539473407)
    (h122 : 122 ∣ 1 + 11 ^ (2 * t))
    (hpSeed : p ∣ (1 + 11 ^ (2 * t)) / 122) : ¬ t ∣ n.factorization 11 / 2 := by
  intro ht
  have he : 2 * (n.factorization 11 / 2) = n.factorization 11 := by omega
  have htDvd : t ∣ n.factorization 11 := he ▸ ht.mul_left 2
  have hRaw : 1 + (11 : ℕ) ^ (2 * t) ∣ 1 + 11 ^ n.factorization 11 := by
    simpa only [Nat.add_comm 1] using pow_add_one_dvd_of_odd_index (a := 11) he4 htOdd htDvd
  exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hp hpSmall).2
    (hpSeed.trans (Nat.div_dvd_div h122 hRaw))

/-- The three composite eleven half-indices supply divisors below the exterior
floor whenever they divide the half-exponent, at every exterior count. -/
theorem core45_exclude_composite_eleven_indices {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    (¬ 191 ^ 2 ∣ n.factorization 11 / 2) ∧ (¬ 191 * 193 ∣ n.factorization 11 / 2) ∧
      (¬ 193 ^ 2 ∣ n.factorization 11 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact exclude_half_index_of_seed_divisor (p := 10068757) h hS hm4 he4 hb hCore
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact exclude_half_index_of_seed_divisor (p := 336927821) h hS hm4 he4 hb hCore
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact exclude_half_index_of_seed_divisor (p := 148997) h hS hm4 he4 hb hCore
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- With seven large exteriors the eleven half-index is one of the catalogued primes. -/
theorem core45_seven_large_at_twenty_eleven_index_prime {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    T.card ≤ 20 → G.card = 7 → t.Prime ∧ t ∈ sevenLargeElevenPrimeIndicesAtTwenty := by
  intro P T G t hCount hG
  obtain ⟨h191, hMiddle, h193⟩ := core45_exclude_composite_eleven_indices h hS hm4 he4 hb hCore
  rcases (core45_seven_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.1 with
    hPrime | hSquare | hMixed | hSquare
  · exact hPrime
  · exact (h191 (hSquare ▸ dvd_refl _)).elim
  · exact (hMiddle (hMixed.1 ▸ dvd_refl _)).elim
  · exact (h193 (hSquare ▸ dvd_refl _)).elim

#print axioms core45_exclude_composite_eleven_indices
#print axioms core45_seven_large_at_twenty_eleven_index_prime

end OMA.Erdos1052Z11CompositeElevenDivisors
