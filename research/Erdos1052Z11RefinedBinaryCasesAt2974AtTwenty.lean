import Erdos1052Z11TerminalWeightThrough5109At2974
import Erdos1052Z11BinaryCasesAt2974AtTwenty
import Erdos1052Z11SmallBinaryWeight989AtTwenty

namespace OMA.Erdos1052Z11RefinedBinaryCasesAt2974AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryCasesAt2974AtTwenty
  (core45_single_nonseed_2974_binary_cases_at_twenty)
open OMA.Erdos1052Z11TerminalWeightThrough5109At2974
  (core45_single_nonseed_2974_weight_le_5109_at_twenty)
open OMA.Erdos1052Z11SmallBinaryWeight989AtTwenty
  (core45_six_large_small_weight_le_989_at_twenty)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- The sharper terminal and small weights leave eight binary exponents. -/
theorem core45_single_nonseed_2974_refined_binary_cases_at_twenty {n b : ℕ}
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
      W ≤ 989 ∧ ∃ r, let w := padicValNat 2 (r + 1)
        N = {r} ∧ 3941 ≤ w ∧ w ≤ 5109 ∧ m = W + 384 + w ∧ m ≤ W + 5493 ∧ m ≤ 6482 ∧
        m ∈ ([5314, 5318, 5794, 5942, 6022, 6082, 6166, 6434] : List ℕ) := by
  intro P T S G m e N W hCount hG hOne
  obtain ⟨_, r, hrOnly, _, _, hmEq, _, hmCases⟩ :=
    core45_single_nonseed_2974_binary_cases_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
  obtain ⟨z, hzOnly, hzBound⟩ :=
    core45_single_nonseed_2974_weight_le_5109_at_twenty h hS hm4 he4 hb hCore he hCount hOne
  change N = {r} at hrOnly
  change N = {z} at hzOnly
  have hrz := Finset.singleton_injective (hrOnly.symm.trans hzOnly)
  subst z
  have hW : W ≤ 989 :=
    (core45_six_large_small_weight_le_989_at_twenty h hS hm4 he4 hb hCore hCount hG).1
  let w := padicValNat 2 (r + 1)
  change w ≤ 5109 at hzBound
  change m = W + 384 + w at hmEq
  change m ∈ ([5314, 5318, 5794, 5942, 6022, 6082, 6166, 6434, 6502] : List ℕ) at hmCases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmCases
  refine ⟨hW, r, hrOnly, by omega, hzBound, hmEq, by omega, by omega, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

#print axioms core45_single_nonseed_2974_refined_binary_cases_at_twenty

end OMA.Erdos1052Z11RefinedBinaryCasesAt2974AtTwenty
