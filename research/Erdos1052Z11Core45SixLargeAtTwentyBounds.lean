import Erdos1052Z11SixLargeAtTwentyExponents
import Erdos1052Z11SixLargeAtTwentyBinaryRefinement

namespace OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents
open OMA.Erdos1052Z11SixLargeAtTwentyBinaryRefinement
  (core45_far_six_large_at_twenty_binary_refinement core45_near_six_large_at_twenty_binary_refinement)

set_option exponentiation.threshold 1000

/-- The common small-product and seed-exponent bounds for the two cores
when exactly six exterior primes exceed the cutoff. -/
theorem core45_six_large_at_twenty_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → (∏ p ∈ S, p) ≤ 10 ^ 503 ∧
      padicValNat 2 n ≤ 114966 ∧ n.factorization 11 ≤ 86038 := by
  intro P T S G hCount hG
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    exact ⟨(core45_near_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hc hcD hCount hG).2,
      core45_near_six_large_at_twenty_exponents h hS hm4 he4 hb hCore hc hcD hCount hG⟩
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) (hcD : c ∣ n) := hClose ⟨c, hc, hcD⟩
    obtain ⟨hm, he⟩ := core45_far_six_large_at_twenty_exponents h hS hm4 he4 hb hCore hAbsent hCount hG
    exact ⟨(core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hAbsent hCount hG).2.trans
      (by decide +kernel), hm.trans (by decide), he.trans (by decide)⟩

/-- The refined binary bound fits both profiles in the fixed half-index catalog. -/
theorem core45_six_large_at_twenty_binary_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → padicValNat 2 n ≤ 77758 := by
  intro P T G hCount hG
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    exact core45_near_six_large_at_twenty_binary_refinement h hS hm4 he4 hb hCore hc hcD hCount hG
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) (hcD : c ∣ n) := hClose ⟨c, hc, hcD⟩
    exact (core45_far_six_large_at_twenty_binary_refinement h hS hm4 he4 hb hCore hAbsent hCount hG).trans
      (by decide)

#print axioms core45_six_large_at_twenty_binary_bound
#print axioms core45_six_large_at_twenty_bounds

end OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds
