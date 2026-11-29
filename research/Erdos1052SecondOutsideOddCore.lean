import Mathlib.Data.Finset.Card

namespace OMA.Erdos1052SecondOutsideOddCore

/-- The difference of two nested finite sets of odd cardinality has even cardinality. -/
theorem card_sdiff_mod_two_eq_zero {P C : Finset ℕ} (hSub : C ⊆ P)
    (hPOdd : P.card % 2 = 1) (hCOdd : C.card % 2 = 1) :
    (P \ C).card % 2 = 0 := by
  have hCard := Finset.card_sdiff_add_card_eq_card hSub
  omega

/-- A least element of that difference has a strictly larger companion. -/
theorem exists_second_of_odd_card {P C : Finset ℕ} {p : ℕ} (hSub : C ⊆ P)
    (hPOdd : P.card % 2 = 1) (hCOdd : C.card % 2 = 1)
    (hp : p ∈ P \ C) (hMin : ∀ q ∈ P \ C, p ≤ q) :
    ∃ q ∈ P \ C, p < q := by
  have hEven := card_sdiff_mod_two_eq_zero hSub hPOdd hCOdd
  have hPos : 0 < (P \ C).card := Finset.card_pos.mpr ⟨p, hp⟩
  by_contra hNone
  have hSingleton : P \ C ⊆ ({p} : Finset ℕ) := by
    intro q hq
    have hLe : q ≤ p := Nat.le_of_not_gt fun hGt => hNone ⟨q, hq, hGt⟩
    exact Finset.mem_singleton.mpr (hLe.antisymm (hMin q hq))
  have hCard : (P \ C).card ≤ 1 := by simpa using Finset.card_le_card hSingleton
  omega

end OMA.Erdos1052SecondOutsideOddCore
