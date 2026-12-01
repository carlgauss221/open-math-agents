import Erdos1052Z11FarFiveLargeAtTwenty
import Erdos1052Z11NearFourLargeAtTwentyResidues
import Erdos1052Z11NearFourLargeAtTwentySmallProduct

namespace OMA.Erdos1052Z11Core45FiveLargeAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45FourLargeAtTwenty (core45_four_large_at_twenty)
open OMA.Erdos1052Z11Core45FourLargeAtTwentyExponents (core45_four_large_at_twenty_exponents)
open OMA.Erdos1052Z11Core45FourLargeBlockCofactorsAtTwenty
  (core45_four_large_impossible_with_block_caps_at_twenty)
open OMA.Erdos1052Z11FarFiveLargeAtTwenty (core45_far_five_large_at_twenty)
open OMA.Erdos1052Z11NearFourLargeAtTwentySmallProduct (core45_near_four_large_at_twenty_small_product)
open OMA.Erdos1052Z11NearFourLargeAtTwentyResidues
  (near_four_large_at_twenty_residues_of_mem near_four_large_at_twenty_410_product_bound
    near_four_large_at_twenty_early_check)

set_option exponentiation.threshold 8000

/-- The two 45-prime cores each require five primes above `10^45` in a
window of at most twenty exterior simple primes. -/
theorem core45_five_large_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → 5 ≤ G.card := by
  intro P T G hCount
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    have hGLo : 4 ≤ G.card := (core45_four_large_at_twenty h hS hm4 he4 hb hCore hCount).1
    by_contra! hSmall
    have hG : G.card = 4 := by omega
    have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 593 :=
      (core45_near_four_large_at_twenty_small_product h hS hm4 he4 hb hCore hc hcD hCount hG).2
    have hJoint : (10 : ℕ) ^ 194 * (∏ p ∈ S, p) ≤ (3 * 10 ^ 399) * (3 * 10 ^ 399) :=
      (Nat.mul_le_mul_left _ hSProd).trans (by decide +kernel)
    have hIndex := (core45_four_large_at_twenty_exponents h hS hm4 he4 hb hCore hCount hG).2.2
    apply core45_four_large_impossible_with_block_caps_at_twenty h hS hm4 he4 hb hCore hCount hG hJoint
    intro sign
    obtain ⟨_, hClear, hCases⟩ := near_four_large_at_twenty_residues_of_mem hIndex sign
    rcases hCases with hFirst | hSecond | hSize
    · obtain ⟨k, _, hResidue, hLower⟩ := near_four_large_at_twenty_early_check (Or.inl hFirst) sign
      exact ⟨k, hResidue, hLower⟩
    · obtain ⟨k, _, hResidue, hLower⟩ := near_four_large_at_twenty_early_check (Or.inr hSecond) sign
      exact ⟨k, hResidue, hLower⟩
    · have hCap : (3 : ℕ) * 10 ^ 399 ≤ 10 ^ 410 := by decide +kernel
      refine ⟨405, (Nat.add_le_add_left hCap _).trans_lt hClear, ?_⟩
      exact (Nat.mul_le_mul_left _ hCap).trans_lt
        (near_four_large_at_twenty_410_product_bound.trans_le hSize)
  · exact core45_far_five_large_at_twenty h hS hm4 he4 hb hCore
      (fun c hc hcD => hClose ⟨c, hc, hcD⟩) hCount

#print axioms core45_five_large_at_twenty

end OMA.Erdos1052Z11Core45FiveLargeAtTwenty
