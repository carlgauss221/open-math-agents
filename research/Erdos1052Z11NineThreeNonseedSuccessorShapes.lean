import Erdos1052Z11NineElevenNotSingleLeaf
import Erdos1052Z11NineThreeNonseedTwoFromEleven

namespace OMA.Erdos1052Z11NineThreeNonseedSuccessorShapes

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineElevenNotSingleLeaf (core45_nine_eleven_not_single_leaf)
open OMA.Erdos1052Z11NineThreeNonseedTwoFromEleven (core45_nine_three_nonseed_two_from_eleven)

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

/-- With one large eleven factor and three nonseeds, two nonseeds descend from
the eleven factor and the other from a single binary factor. -/
theorem core45_nine_three_nonseed_successor_shapes {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 3 →
      ∃ r s t p : ℕ, N = {r, s, t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ r < Y ∧ s < Y ∧
        p ∈ B ∧ C p = {t} ∧ (∀ x ∈ B, x ≠ p → C x = ∅) ∧ C s = ∅ ∧ C t = ∅ ∧
        ((C Y = {r, s} ∧ C r = ∅) ∨ (C Y = {r} ∧ C r = {s})) := by
  intro P T G m e X Y B E N C hCount hNine hOne hThree
  obtain ⟨hYG, hYChildren, hNoLeaf⟩ :=
    core45_nine_eleven_not_single_leaf h hS hm4 he4 hb hCore hCount hNine hOne
  exact core45_nine_three_nonseed_two_from_eleven h hS hm4 he4 hb hCore hCount hNine hOne hThree
    hYG hYChildren hNoLeaf

#print axioms core45_nine_three_nonseed_successor_shapes

end OMA.Erdos1052Z11NineThreeNonseedSuccessorShapes
