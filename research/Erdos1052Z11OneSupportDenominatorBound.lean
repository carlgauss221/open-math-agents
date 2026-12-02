import Erdos1052Z11MixedDenominatorGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OneSupportDenominatorBound

open scoped BigOperators
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix_of_scale)
open private W from Erdos1052Z11Without240283

/-- Among four tail denominators, any two distinct ones meet the first
three bounded denominators. -/
theorem one_of_two_tail_denominators_lt {D : Finset ℕ} {x y L : ℕ} {R : ℚ}
    (hD : D.card = 4) (hx : x ∈ D) (hy : y ∈ D.erase x)
    (hPos : ∀ p ∈ D, 0 < p) (hR : 0 ≤ R)
    (hScale : 1022 * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    x < L ^ 4 ∨ y < L ^ 4 := by
  by_cases hX : x < L ^ 4
  · exact Or.inl hX
  have hErase : (D.erase x).card = 3 := by
    rw [Finset.card_erase_of_mem hx, hD]
  obtain ⟨U, hUD, hUCard, hBound, _⟩ :=
    exists_mixed_denominator_prefix_of_scale (k := 3) (show D.card ≤ 9 by omega)
      (show 3 ≤ D.card by omega) hPos hR hScale hBalance
  change (∀ p ∈ U, p < L ^ 4) at hBound
  have hEraseSub : U ⊆ D.erase x := by
    intro p hp
    have hNe : p ≠ x := fun heq => hX (heq ▸ hBound p hp)
    exact Finset.mem_erase.mpr ⟨hNe, hUD hp⟩
  have hUEq := Finset.eq_of_subset_of_card_le hEraseSub (by omega)
  exact Or.inr (hBound y (hUEq.symm ▸ hy))

#print axioms one_of_two_tail_denominators_lt

end OMA.Erdos1052Z11OneSupportDenominatorBound
