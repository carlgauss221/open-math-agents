import Erdos1052Z11Core45ReducedDenominator
import Erdos1052Z11LargeTailAbundanceGap
import Erdos1052Z11WeightedExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourLargeReducedGap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le_of_product)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_at_seven_reduced)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private W from Erdos1052Z11Without240283

/-- When the large tail and both seed powers greatly exceed the reduced
small-prefix denominator, the abundance equation cannot hold. -/
theorem core45_no_balance_of_four_large_tail {n b M L : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hm : L ≤ 2 ^ padicValNat 2 n) (he : L ≤ 11 ^ n.factorization 11)
    (hScale : 1022 * (10 ^ 194 * M) < L) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    G.card ≤ 4 → (∏ p ∈ S, p) ≤ M → (∀ p ∈ G, L ≤ p) → False := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let D := C ∪ S
  intro hCard hSmall hLarge
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hSOut (p : ℕ) (hp : p ∈ S) : p ∈ P ∧ p ∉ C :=
    Finset.mem_sdiff.mp ((Finset.mem_filter.mp hp).1)
  have hDP : D ⊆ P := Finset.union_subset hCP (fun p hp => (hSOut p hp).1)
  have hDisjoint : Disjoint C S := Finset.disjoint_left.mpr fun p hpC hpS => (hSOut p hpS).2 hpC
  have hD := core45_prefix_reduced_den_le_of_product hb hDisjoint
    (fun p hp => (hP p (hSOut p hp).1).1.pos) hSmall
  have hTail : P \ D = G := by
    ext p
    simp only [D, G, S, T, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hpP, hpOut⟩
      have hpC : p ∉ C := fun hpC => hpOut (Or.inl hpC)
      refine ⟨⟨hpP, hpC⟩, lt_of_not_ge fun hpSmall => ?_⟩
      exact hpOut (Or.inr ⟨⟨hpP, hpC⟩, hpSmall⟩)
    · rintro ⟨⟨hpP, hpC⟩, hpLarge⟩
      exact ⟨hpP, fun hpD => hpD.elim hpC (fun hpS => hpLarge.not_ge hpS.2)⟩
  have hTailCard : (P \ D).card ≤ 7 := by
    rw [hTail]
    exact hCard.trans (by decide)
  have hTailFloor : ∀ p ∈ P \ D, L ≤ p := by
    rw [hTail]
    exact hLarge
  exact (no_abundance_balance_of_large_tail_at_seven_reduced (fun p hp => (hP p hp).1.pos)
    hDP hD hTailCard hTailFloor hm he hScale) (abundance_eq_of_balance hP E)

#print axioms core45_no_balance_of_four_large_tail

end OMA.Erdos1052Z11FourLargeReducedGap
