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

/-- An exterior prefix bounds the reduced denominator. The abundance balance
is impossible if the remaining tail and both seed powers exceed that scale. -/
theorem core45_no_balance_of_large_exterior_tail {n b M L : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hm : L ≤ 2 ^ padicValNat 2 n) (he : L ≤ 11 ^ n.factorization 11)
    (hScale : 1022 * (10 ^ 194 * M) < L) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    U ⊆ T → (T \ U).card ≤ 7 → (∏ p ∈ U, p) ≤ M →
      (∀ p ∈ T \ U, L ≤ p) → False := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let D := C ∪ U
  change U ⊆ T → (T \ U).card ≤ 7 → (∏ p ∈ U, p) ≤ M →
    (∀ p ∈ T \ U, L ≤ p) → False
  intro hU hCount hProduct hTail
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hUOut (p : ℕ) (hp : p ∈ U) : p ∈ P ∧ p ∉ C :=
    Finset.mem_sdiff.mp (hU hp)
  have hDP : D ⊆ P := Finset.union_subset hCoreP (fun p hp => (hUOut p hp).1)
  have hDisjoint : Disjoint C U :=
    Finset.disjoint_left.mpr fun p hpC hpU => (hUOut p hpU).2 hpC
  have hDen := core45_prefix_reduced_den_le_of_product hb hDisjoint
    (fun p hp => (hP p (hUOut p hp).1).1.pos) hProduct
  have hTailEq : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hTailCard : (P \ D).card ≤ 7 := by
    rw [hTailEq]
    exact hCount
  have hTailFloor : ∀ p ∈ P \ D, L ≤ p := by
    rw [hTailEq]
    exact hTail
  exact (no_abundance_balance_of_large_tail_at_seven_reduced (fun p hp => (hP p hp).1.pos)
    hDP hDen hTailCard hTailFloor hm he hScale) (abundance_eq_of_balance hP E)

/-- A tail of up to four large exteriors gives the gap with the remaining
small exteriors as the prefix. -/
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
  change G.card ≤ 4 → (∏ p ∈ S, p) ≤ M → (∀ p ∈ G, L ≤ p) → False
  intro hCard hSmall hLarge
  have hTail : T \ S = G := by
    ext p
    simp only [G, S, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hpT, hpOut⟩
      exact ⟨hpT, lt_of_not_ge (fun hpSmall => hpOut ⟨hpT, hpSmall⟩)⟩
    · rintro ⟨hpT, hpLarge⟩
      exact ⟨hpT, fun hpS => hpLarge.not_ge hpS.2⟩
  have hTailCard : (T \ S).card ≤ 7 := by
    rw [hTail]
    exact hCard.trans (by decide)
  have hTailFloor : ∀ p ∈ T \ S, L ≤ p := by
    rw [hTail]
    exact hLarge
  exact core45_no_balance_of_large_exterior_tail (U := S) h hS hb hCore hm he hScale
    (Finset.filter_subset _ _) hTailCard hSmall hTailFloor

#print axioms core45_no_balance_of_large_exterior_tail
#print axioms core45_no_balance_of_four_large_tail

end OMA.Erdos1052Z11FourLargeReducedGap
