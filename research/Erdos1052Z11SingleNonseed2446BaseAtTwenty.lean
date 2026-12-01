import Erdos1052Z11BinaryCasesAt2446AtTwenty
import Erdos1052Z11SmallBinaryWeight1020AtTwenty
import Erdos1052Z11Core45ExteriorParity
import Erdos1052Z11ExcludeNearAt2446

namespace OMA.Erdos1052Z11SingleNonseed2446BaseAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_even_exterior_card)
open OMA.Erdos1052Z11ExcludeNearAt2446 (core45_eleven_exponent_ge_2458_at_most_six_large)
open OMA.Erdos1052Z11BinaryCasesAt2446AtTwenty (core45_single_nonseed_2446_binary_cases_of_small_weight)
open OMA.Erdos1052Z11SmallBinaryWeight1020AtTwenty (core45_six_large_small_weight_le_1020_at_twenty)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

/-- At exponent 2446 the exterior count is twenty and the binary exponent
is at one of the two smallest remaining values. -/
theorem core45_single_large_nonseed_2446_base_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2446) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → T.card = 20 ∧ S.card = 14 ∧ W ≤ 1020 ∧
      ∃ r, N = {r} ∧ 3910 ≤ padicValNat 2 (r + 1) ∧ padicValNat 2 (r + 1) ≤ 4195 ∧
        ((m = 5314 ∧ 735 ≤ W) ∨ (m = 5318 ∧ 739 ≤ W)) := by
  intro P T S G m e N W hCount hG hOne
  have hEven : T.card % 2 = 0 := core45_even_exterior_card h hS hm4 he4 hb hCore
  have hTwenty : T.card = 20 := by
    by_contra! hNot
    have hOld := core45_eleven_exponent_ge_2458_at_most_six_large h hS hm4 he4 hb hCore
      (by change T.card ≤ 18; omega) (show G.card ≤ 6 by omega)
    omega
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hW : W ≤ 1020 := (core45_six_large_small_weight_le_1020_at_twenty
    h hS hm4 he4 hb hCore hCount hG).1
  exact ⟨hTwenty, by omega, hW, core45_single_nonseed_2446_binary_cases_of_small_weight
    h hS hm4 he4 hb hCore he hCount hG hOne hW⟩

#print axioms core45_single_large_nonseed_2446_base_at_twenty

end OMA.Erdos1052Z11SingleNonseed2446BaseAtTwenty
