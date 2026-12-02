import Erdos1052Z11SingleNonseedWeightCut2974AtTwenty
import Erdos1052Z11SmallBinaryWeight1020AtTwenty
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11Core45BinaryAtTwenty
import Erdos1052Z11NearEighteenBinaryHalfCatalog

namespace OMA.Erdos1052Z11BinaryCasesAt2974AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleNonseedWeightCut2974AtTwenty
  (core45_single_nonseed_2974_weight_le_5142_at_twenty)
open OMA.Erdos1052Z11SmallBinaryWeight1020AtTwenty (core45_six_large_small_weight_le_1020_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem half_indices_through_3273 :
    nearEighteenBinaryHalfIndices.filter (fun k => decide (2657 ≤ k ∧ k ≤ 3273)) =
      [2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251] := by
  decide +kernel

/-- At eleven exponent 2974, the successor bound for the unique large nonseed
leaves nine possible binary exponents and a lower bound on the small weight. -/
theorem core45_single_nonseed_2974_binary_cases_at_twenty {n b : ℕ}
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
      W ≤ 1020 ∧ ∃ r, let w := padicValNat 2 (r + 1)
        N = {r} ∧ 3910 ≤ w ∧ w ≤ 5142 ∧ m = W + 384 + w ∧ m ≤ W + 5526 ∧
        m ∈ ([5314, 5318, 5794, 5942, 6022, 6082, 6166, 6434, 6502] : List ℕ) := by
  intro P T S G m e N W hCount hG hOne
  obtain ⟨r, hrOnly, hrHi, _⟩ :=
    core45_single_nonseed_2974_weight_le_5142_at_twenty h hS hm4 he4 hb hCore he hCount hOne
  change N = {r} at hrOnly
  let w := padicValNat 2 (r + 1)
  change w ≤ 5142 at hrHi
  have hW : W ≤ 1020 :=
    (core45_six_large_small_weight_le_1020_at_twenty h hS hm4 he4 hb hCore hCount hG).1
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hVal
  rw [hG, hOne, hrOnly, Finset.sum_singleton] at hVal
  change m = W + (6 - 1) + w + 379 at hVal
  have hmEq : m = W + 384 + w := by omega
  have hsLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hmHi : m ≤ 6546 := by omega
  have hsMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
    (hmHi.trans (by decide : 6546 ≤ 109630))).1
  have hsFilter : m / 2 ∈ nearEighteenBinaryHalfIndices.filter (fun k => decide (2657 ≤ k ∧ k ≤ 3273)) :=
    List.mem_filter.mpr ⟨hsMem, decide_eq_true ⟨hsLo, by omega⟩⟩
  rw [half_indices_through_3273] at hsFilter
  change m % 4 = 2 at hm4
  have hTwice : 2 * (m / 2) = m := by omega
  refine ⟨hW, r, hrOnly, by omega, hrHi, hmEq, by omega, ?_⟩
  rw [← hTwice]
  exact List.mem_map.mpr ⟨m / 2, hsFilter, rfl⟩

#print axioms core45_single_nonseed_2974_binary_cases_at_twenty

end OMA.Erdos1052Z11BinaryCasesAt2974AtTwenty
