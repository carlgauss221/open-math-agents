import Erdos1052Z11BinaryHalfModEight

namespace OMA.Erdos1052Z11ElevenSeedDivisorModThree

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)

/-- Every divisor of the normalized eleven seed is one modulo three. -/
theorem core45_normalized_eleven_seed_divisor_mod_three {n b d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hd : d ∣ (1 + 11 ^ n.factorization 11) / 122) : d % 3 = 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  have hSeeds := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hDvd : d ∣ ∏ p ∈ T, p := (hd.trans (dvd_mul_left _ _)).trans hSeeds
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hMod : ∀ p ∈ T, p % 3 = 1 := core45_exterior_mod_three h hS hm4 hb hCore
  rw [← prime_divisor_filter_product_eq hPrime hDvd]
  exact Finset.prod_induction id (fun z : ℕ => z % 3 = 1)
    (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) (by decide)
    (fun p hp => hMod p (Finset.mem_of_mem_filter _ hp))

#print axioms core45_normalized_eleven_seed_divisor_mod_three

end OMA.Erdos1052Z11ElevenSeedDivisorModThree
