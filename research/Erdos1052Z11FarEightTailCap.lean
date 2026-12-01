import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEightTailCap

open scoped BigOperators
open private W from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private abundance_tail_le_pow_of_grouped_weights from Erdos1052Z11AbundanceTailWithFourLarge

/-- Eight large exterior factors occupy one place in a short tail bound. -/
theorem far_eight_grouped_tail_cap {P C D : Finset ℕ} {j L : ℕ}
    (hCP : C ⊆ P) (hCount : (P \ C).card ≤ 18)
    (hEight : ((P \ C).filter fun p => 10 ^ 45 < p).card = 8)
    (hDP : D ⊆ P) (hDCard : D.card = C.card + j) (hj : j ≤ 10)
    (hShort : ∀ p ∈ D \ C, p ≤ 10 ^ 45) (hL : 0 < L) (hLHi : L ≤ 10 ^ 44)
    (hFloor : ∀ p ∈ P \ D, L ≤ p) :
    (∏ p ∈ P \ D, W p) ≤ W L ^ (11 - j) := by
  let G := (P \ C).filter fun p => 10 ^ 45 < p
  have hGCard : G.card = 8 := hEight
  have hGSub : G ⊆ P \ D := by
    intro p hp
    obtain ⟨hpT, hpLarge⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hpT
    exact Finset.mem_sdiff.mpr ⟨hpP, fun hpD =>
      (hShort p (Finset.mem_sdiff.mpr ⟨hpD, hpC⟩)).not_gt hpLarge⟩
  have hBudget : (P \ D).card + 1 ≤ (11 - j) + G.card := by
    have hWhole := Finset.card_sdiff_add_card_eq_card hCP
    have hTail := Finset.card_sdiff_add_card_eq_card hDP
    omega
  refine abundance_tail_le_pow_of_grouped_weights hGSub hBudget
    (fun _ hp => (Finset.mem_filter.mp hp).2.le) (by decide) hL hFloor ?_
  rw [hGCard]
  exact (by decide +kernel : W (10 ^ 45) ^ 8 ≤ W (10 ^ 44)).trans
    (weight_antitone_of_pos hL hLHi)

#print axioms far_eight_grouped_tail_cap

end OMA.Erdos1052Z11FarEightTailCap
