import Erdos1052Z11BinaryExclusionsFromSeedDivisors2974
import Erdos1052Z11RefinedBinaryCasesAt2974AtTwenty

namespace OMA.Erdos1052Z11TwoBinaryCasesAt2974AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryExclusionsFromSeedDivisors2974
  (binaryExponentsExcludedByDivisors2974 core45_binary_exponents_excluded_by_seed_divisors_2974)
open OMA.Erdos1052Z11RefinedBinaryCasesAt2974AtTwenty
  (core45_single_nonseed_2974_refined_binary_cases_at_twenty)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- The divisors of the normalized binary seed at the six excluded
indices leave exactly two cases in the binary catalog for exponent 2974. -/
theorem core45_single_nonseed_2974_two_binary_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2974) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      (m = 5314 ∨ m = 5318) ∧ W ≤ 989 ∧ ∃ r, let w := padicValNat 2 (r + 1)
        N = {r} ∧ 3941 ≤ w ∧ w ≤ 4934 ∧ m = W + 384 + w := by
  intro P T S G m e N W hCount hG hN
  obtain ⟨hW, r, hr, hwLo, _, hmEq, _, _, hmCases⟩ :=
    core45_single_nonseed_2974_refined_binary_cases_at_twenty h hS hm4 he4 hb hCore he hCount hG hN
  have hmAvoid := core45_binary_exponents_excluded_by_seed_divisors_2974 h hS hm4 he4 hb hCore
  change m ∉ binaryExponentsExcludedByDivisors2974 at hmAvoid
  change m ∈ ([5314, 5318, 5794, 5942, 6022, 6082, 6166, 6434] : List ℕ) at hmCases
  simp only [binaryExponentsExcludedByDivisors2974, List.mem_cons, List.not_mem_nil, or_false] at hmAvoid hmCases
  have hm : m = 5314 ∨ m = 5318 := by omega
  change m = W + 384 + padicValNat 2 (r + 1) at hmEq
  exact ⟨hm, hW, r, hr, hwLo, by omega, hmEq⟩

#print axioms core45_single_nonseed_2974_two_binary_cases_at_twenty

end OMA.Erdos1052Z11TwoBinaryCasesAt2974AtTwenty
