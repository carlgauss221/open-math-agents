import Erdos1052Z11NineThreeNonseedTreeBinaryFloor
import Erdos1052Z11NineFiveBinarySupplierAboveFloor
import Erdos1052Z11NineFourBinaryForcedSupplier
import Erdos1052Z11NineExcludeOneElevenTwoNonseeds

namespace OMA.Erdos1052Z11NineOneElevenForcesBinarySupplier

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineExcludeOneElevenTwoNonseeds (core45_nine_one_eleven_remaining_counts)
open OMA.Erdos1052Z11NineThreeNonseedTreeBinaryFloor
  (core45_nine_three_nonseed_binary_floor_without_binary_supplier)
open OMA.Erdos1052Z11NineFiveBinarySupplierAboveFloor
  (core45_nine_at_most_five_binary_factors_force_supplier)
open OMA.Erdos1052Z11NineFourBinaryForcedSupplier
  (core45_nine_four_binary_factors_force_supplier)

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

/-- One large eleven factor forces a large nonseed in the successor of a
large binary factor, for both possible allocations of the other primes. -/
theorem core45_nine_one_eleven_factor_forces_binary_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 1 →
      ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1 := by
  intro P T G m e X Y B E N hCount hNine hOne
  rcases core45_nine_one_eleven_remaining_counts h hS hm4 he4 hb hCore hCount hNine hOne with
    ⟨hFive, hThree⟩ | ⟨hFour, _⟩
  · by_contra! hNone
    have hFloor := core45_nine_three_nonseed_binary_floor_without_binary_supplier
      h hS hm4 he4 hb hCore hCount hNine hOne hThree hNone
    obtain ⟨p, hp, q, hq, hd⟩ := core45_nine_at_most_five_binary_factors_force_supplier
      h hS hm4 he4 hb hCore hCount hNine hFive.le hFloor
    exact hNone p hp q hq hd
  · exact core45_nine_four_binary_factors_force_supplier h hS hm4 he4 hb hCore hCount hNine hFour

#print axioms core45_nine_one_eleven_factor_forces_binary_supplier

end OMA.Erdos1052Z11NineOneElevenForcesBinarySupplier
