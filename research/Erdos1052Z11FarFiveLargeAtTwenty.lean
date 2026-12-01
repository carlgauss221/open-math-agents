import Erdos1052Z11Core45FourLargeBlockCofactorsAtTwenty
import Erdos1052Z11FarFourLargeAtTwentySmallProduct

namespace OMA.Erdos1052Z11FarFiveLargeAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45FourLargeAtTwenty (core45_four_large_at_twenty)
open OMA.Erdos1052Z11Core45FourLargeAtTwentyExponents (core45_four_large_at_twenty_exponents)
open OMA.Erdos1052Z11Core45FourLargeBlockCofactorsAtTwenty
  (core45_four_large_impossible_with_block_caps_at_twenty)
open OMA.Erdos1052Z11FarFourLargeAtTwentySmallProduct (core45_far_four_large_at_twenty_small_product)
open OMA.Erdos1052Z11FarFourLargeAtTwentyResidues
  (far_four_large_at_twenty_residues_of_mem far_four_large_at_twenty_product_bound)

set_option exponentiation.threshold 4000

/-- In either distant profile, a twenty-exterior window requires at least
five exterior primes larger than ten to the forty-fifth. -/
theorem core45_far_five_large_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → 5 ≤ G.card := by
  intro P T G hCount
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hGLo : 4 ≤ G.card := (core45_four_large_at_twenty h hS hm4 he4 hb hCore hCount).1
  by_contra! hSmall
  have hG : G.card = 4 := by omega
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 535 :=
    (core45_far_four_large_at_twenty_small_product h hS hm4 he4 hb hCore hAbsent hCount hG).2
  have hJoint : (10 : ℕ) ^ 194 * (∏ p ∈ S, p) ≤ 10 ^ 365 * 10 ^ 365 :=
    (Nat.mul_le_mul_left _ hSProd).trans (by decide +kernel)
  have hIndex := (core45_four_large_at_twenty_exponents h hS hm4 he4 hb hCore hCount hG).2.2
  apply core45_four_large_impossible_with_block_caps_at_twenty h hS hm4 he4 hb hCore hCount hG hJoint
  intro sign
  obtain ⟨hClear, hSize⟩ := far_four_large_at_twenty_residues_of_mem hIndex sign
  exact ⟨360, hClear, far_four_large_at_twenty_product_bound.trans_le hSize⟩

#print axioms core45_far_five_large_at_twenty

end OMA.Erdos1052Z11FarFiveLargeAtTwenty
