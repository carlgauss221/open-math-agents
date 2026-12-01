import Erdos1052Z11FarFiveLargeAtTwentyExponents
import Erdos1052Z11NearFiveLargeAtTwentyExponents

namespace OMA.Erdos1052Z11Core45FiveLargeAtTwentyExponents

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarFiveLargeAtTwentyDenominators (core45_far_five_large_at_twenty_small_product)
open OMA.Erdos1052Z11FarFiveLargeAtTwentyExponents (core45_far_five_large_at_twenty_exponents)
open OMA.Erdos1052Z11NearFiveLargeAtTwentyExponents
  (core45_near_five_large_at_twenty_small_product core45_near_five_large_at_twenty_exponents
    nearFiveLargeAtTwentyBinaryHalfIndices nearFiveLargeAtTwentyElevenHalfIndices)

set_option exponentiation.threshold 1000

/-- A common product and exponent window for the close and distant profiles
at exactly five large exterior primes. The distant theorem gives tighter bounds. -/
theorem core45_five_large_at_twenty_exponents {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 5 → (∏ p ∈ S, p) ≤ 10 ^ 548 ∧
      m ≤ 43242 ∧ e ≤ 45782 ∧ m / 2 ∈ nearFiveLargeAtTwentyBinaryHalfIndices ∧
        (e / 2).Prime ∧ e / 2 ∈ nearFiveLargeAtTwentyElevenHalfIndices := by
  intro P T G S m e hCount hG
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    exact ⟨(core45_near_five_large_at_twenty_small_product h hS hm4 he4 hb hCore hc hcD hCount hG).2,
      core45_near_five_large_at_twenty_exponents h hS hm4 he4 hb hCore hc hcD hCount hG⟩
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) (hcD : c ∣ n) := hClose ⟨c, hc, hcD⟩
    have hSProd := (core45_far_five_large_at_twenty_small_product h hS hm4 he4 hb hCore hAbsent hCount hG).2
    obtain ⟨hm, he, hsMem, htPrime, htMem⟩ :=
      core45_far_five_large_at_twenty_exponents h hS hm4 he4 hb hCore hAbsent hCount hG
    refine ⟨hSProd.trans (by decide +kernel), by omega, by omega, ?_, htPrime, ?_⟩
    · exact List.mem_filter.mpr ⟨(List.mem_filter.mp hsMem).1, decide_eq_true (by omega)⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htMem).1, by omega⟩

#print axioms core45_five_large_at_twenty_exponents

end OMA.Erdos1052Z11Core45FiveLargeAtTwentyExponents
