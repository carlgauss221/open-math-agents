import Erdos1052Z11SingleNonseedWeightCut2558AtTwenty
import Erdos1052Z11SmallBinaryWeight1020AtTwenty
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11Core45BinaryAtTwenty
import Erdos1052Z11NearEighteenBinaryHalfCatalog

namespace OMA.Erdos1052Z11BinaryCasesAt2558AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleNonseedWeightCut2558AtTwenty
  (core45_single_nonseed_2558_weight_le_4389_at_twenty)
open OMA.Erdos1052Z11SmallBinaryWeight1020AtTwenty (core45_six_large_small_weight_le_1020_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem half_indices_through_2896 :
    nearEighteenBinaryHalfIndices.filter (fun k => decide (2657 ≤ k ∧ k ≤ 2896)) =
      [2657, 2659] := by decide +kernel

/-- At eleven exponent 2558 with at most twenty exteriors, six large, and
one large nonseed, the binary exponent is 5314 or 5318. -/
theorem core45_single_nonseed_2558_binary_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2558) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      ∃ r, N = {r} ∧ 3910 ≤ padicValNat 2 (r + 1) ∧ padicValNat 2 (r + 1) ≤ 4389 ∧
        m = W + 384 + padicValNat 2 (r + 1) ∧
        ((m = 5314 ∧ 541 ≤ W) ∨ (m = 5318 ∧ 545 ≤ W)) := by
  intro P T S G m e N W hCount hG hOne
  obtain ⟨r, hrOnly, hrHi, _⟩ := core45_single_nonseed_2558_weight_le_4389_at_twenty
    h hS hm4 he4 hb hCore he hCount hOne
  change N = {r} at hrOnly
  let w := padicValNat 2 (r + 1)
  change w ≤ 4389 at hrHi
  have hW : W ≤ 1020 :=
    (core45_six_large_small_weight_le_1020_at_twenty h hS hm4 he4 hb hCore hCount hG).1
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hVal
  rw [hG, hOne, hrOnly, Finset.sum_singleton] at hVal
  change m = W + (6 - 1) + w + 379 at hVal
  have hmEq : m = W + 384 + w := by omega
  have hsLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hmHi : m ≤ 5793 := by omega
  have hsMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
    (hmHi.trans (by decide : 5793 ≤ 109630))).1
  have hsFilter : m / 2 ∈ nearEighteenBinaryHalfIndices.filter (fun k => decide (2657 ≤ k ∧ k ≤ 2896)) :=
    List.mem_filter.mpr ⟨hsMem, decide_eq_true ⟨hsLo, by omega⟩⟩
  rw [half_indices_through_2896] at hsFilter
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsFilter
  change m % 4 = 2 at hm4
  refine ⟨r, hrOnly, by change 3910 ≤ w; omega, hrHi, hmEq, ?_⟩
  omega

#print axioms core45_single_nonseed_2558_binary_cases_at_twenty

end OMA.Erdos1052Z11BinaryCasesAt2558AtTwenty
