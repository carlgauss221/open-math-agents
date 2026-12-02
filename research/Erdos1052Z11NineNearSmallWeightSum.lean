import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace OMA.Erdos1052Z11NineNearSmallWeightSum

open scoped BigOperators

/-- The nested weight bounds constrain the total even when the seven-element
set intersects both of the sets with pointwise bounds. -/
theorem nine_near_small_weight_sum {α : Type*} [DecidableEq α]
    {S V U W : Finset α} {w : α → ℕ}
    (hSCard : S.card ≤ 11) (hVS : V ⊆ S) (hVCard : V.card = 7)
    (hVSum : (∑ p ∈ V, w p) ≤ 285)
    (hUS : U ⊆ S) (hUCard : U.card = 10) (hWU : W ⊆ U) (hWCard : W.card = 9)
    (hWWeight : ∀ p ∈ W, w p ≤ 91) (hUWeight : ∀ p ∈ U, w p ≤ 117)
    (hSWeight : ∀ p ∈ S, w p ≤ 141) : (∑ p ∈ S, w p) ≤ 725 := by
  let S' := S \ V
  let U' := U \ V
  let W' := W \ V
  have hU'S' : U' ⊆ S' := Finset.sdiff_subset_sdiff_left V hUS
  have hW'U' : W' ⊆ U' := Finset.sdiff_subset_sdiff_left V hWU
  have hS'Card : S'.card ≤ 4 := by
    have h : S'.card + V.card = S.card := Finset.card_sdiff_add_card_eq_card hVS
    omega
  have hU'Card : 3 ≤ U'.card := by
    have h : U.card ≤ U'.card + V.card := Finset.card_le_card_sdiff_add_card
    omega
  have hW'Card : 2 ≤ W'.card := by
    have h : W.card ≤ W'.card + V.card := Finset.card_le_card_sdiff_add_card
    omega
  have hSumBound (T : Finset α) (c : ℕ) (h : ∀ p ∈ T, w p ≤ c) :
      (∑ p ∈ T, w p) ≤ T.card * c := calc
    _ ≤ ∑ _p ∈ T, c := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
  have hW'Sum := hSumBound W' 91 (fun p hp => hWWeight p (Finset.mem_sdiff.mp hp).1)
  have hMidSum := hSumBound (U' \ W') 117 fun p hp =>
    hUWeight p (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hHighSum := hSumBound (S' \ U') 141 fun p hp =>
    hSWeight p (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hU'Partition := Finset.sum_sdiff (f := w) hW'U'
  have hS'Partition := Finset.sum_sdiff (f := w) hU'S'
  have hMidCount := Finset.card_sdiff_add_card_eq_card hW'U'
  have hHighCount := Finset.card_sdiff_add_card_eq_card hU'S'
  have hS'Sum : (∑ p ∈ S', w p) ≤ 440 := by omega
  rw [← Finset.sum_sdiff (f := w) hVS]
  exact Nat.add_le_add hS'Sum hVSum

#print axioms nine_near_small_weight_sum

end OMA.Erdos1052Z11NineNearSmallWeightSum
