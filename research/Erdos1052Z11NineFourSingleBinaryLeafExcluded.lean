import Erdos1052Z11NineFourSingleBinaryLeafWindow
import Erdos1052Z11NineSophieSingleLeafComposites

namespace OMA.Erdos1052Z11NineFourSingleBinaryLeafExcluded

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineFourSingleBinaryLeafWindow (core45_nine_four_single_binary_leaf_window)
open OMA.Erdos1052Z11NineSophieSingleLeafComposites (nine_sophie_single_leaf_block_not_prime)

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

/-- In the four-nonseed allocation the sole binary supplier cannot have just one leaf. -/
theorem core45_nine_four_single_binary_leaf_impossible {n b p t : ℕ}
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
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 4 →
      p ∈ B → t ∈ N → C p = {t} → C t = ∅ →
      (∀ x ∈ B, x ≠ p → C x = ∅) → False := by
  intro P T G m e X Y B E N C hCount hNine hOne hFour hp ht hCp hCt hOther
  obtain ⟨huLo, huHi, huPrime, sign, hBlockPrime⟩ :=
    core45_nine_four_single_binary_leaf_window h hS hm4 he4 hb hCore
      hCount hNine hOne hFour hp ht hCp hCt hOther
  exact (nine_sophie_single_leaf_block_not_prime sign huPrime huLo huHi) hBlockPrime

#print axioms core45_nine_four_single_binary_leaf_impossible

end OMA.Erdos1052Z11NineFourSingleBinaryLeafExcluded
