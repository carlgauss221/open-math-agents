import Erdos1052Z11Core45LowElevenThreeNonseeds
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds

namespace OMA.Erdos1052Z11Core45SixLargeThirdNonseedBinarySupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45LowElevenThreeNonseeds (core45_three_nonseed_remaining_supplier_cases)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
  (core45_six_large_small_binary_weight_bounds core45_exterior_binary_weight_split)

set_option maxRecDepth 17000
set_option maxHeartbeats 9500000

/-- The eleven successor bound leaves room for only two of the three large
nonseeds in its cluster. The third therefore has a direct binary supplier. -/
theorem core45_six_large_third_nonseed_binary_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 3 →
      ∀ y ∈ E, y + 1 ≤ 2 ^ 3095 → ∀ r ∈ N, r ∣ y + 1 →
        ∀ q ∈ N, q ≠ r → (q ∣ y + 1 ∨ q ∣ r + 1) →
          ∃ s ∈ N, ∃ p ∈ B, s ≠ r ∧ s ≠ q ∧ N = {r, q, s} ∧
            s + 1 ≤ p ∧ s ∣ p + 1 ∧ padicValNat 2 (s + 1) ≤ m / 4 + 5 := by
  intro P T G m e B E N hCount hG hE hN y hyE hyCap r hrN hrDvd q hqN hqr hLink
  rcases core45_three_nonseed_remaining_supplier_cases h hS hm4 he4 hb hCore
    hE hN y hyE hyCap r hrN hrDvd q hqN hqr hLink with hShort | hBinary
  · let S := T.filter (fun p => p ≤ 10 ^ 45)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    have hSmall := (core45_six_large_small_binary_weight_bounds h hS hm4 he4 hb hCore hCount hG).1
    change (∑ p ∈ S, w p) ≤ 1528 at hSmall
    have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
    change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
    change (∑ p ∈ N, w p) ≤ 3095 + 3 at hShort
    omega
  · obtain ⟨s, hsN, p, hpB, hsr, hsq, hTriple, hsBefore, hsDvd, hsWeight, _⟩ := hBinary
    exact ⟨s, hsN, p, hpB, hsr, hsq, hTriple, hsBefore, hsDvd, hsWeight⟩

#print axioms core45_six_large_third_nonseed_binary_supplier

end OMA.Erdos1052Z11Core45SixLargeThirdNonseedBinarySupplier
