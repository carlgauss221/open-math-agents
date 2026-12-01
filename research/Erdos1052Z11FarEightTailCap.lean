import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEightTailCap

set_option maxHeartbeats 4000000

open scoped BigOperators
open private W from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private abundance_tail_le_pow_of_grouped_weights from Erdos1052Z11AbundanceTailWithFourLarge

/-- A group of k exterior weights that fits under one floor weight saves
k minus one places beyond a short prefix. -/
theorem grouped_exterior_tail_cap {P C D H : Finset ℕ} {j k B L : ℕ}
    (hCP : C ⊆ P) (hCount : (P \ C).card ≤ 18)
    (hH : H ⊆ P \ C) (hHCard : H.card = k) (hBig : ∀ p ∈ H, B < p)
    (hDP : D ⊆ P) (hDCard : D.card = C.card + j)
    (hShort : ∀ p ∈ D \ C, p ≤ B) (hB : 0 < B) (hL : 0 < L)
    (hFloor : ∀ p ∈ P \ D, L ≤ p) (hGroup : W B ^ k ≤ W L) :
    (∏ p ∈ P \ D, W p) ≤ W L ^ (19 - k - j) := by
  have hHSub : H ⊆ P \ D := by
    intro p hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hH hp)
    exact Finset.mem_sdiff.mpr ⟨hpP, fun hpD =>
      (hShort p (Finset.mem_sdiff.mpr ⟨hpD, hpC⟩)).not_gt (hBig p hp)⟩
  have hBudget : (P \ D).card + 1 ≤ (19 - k - j) + H.card := by
    have hWhole := Finset.card_sdiff_add_card_eq_card hCP
    have hTail := Finset.card_sdiff_add_card_eq_card hDP
    omega
  exact abundance_tail_le_pow_of_grouped_weights hHSub hBudget
    (fun p hp => (hBig p hp).le) hB hL hFloor (by simpa only [hHCard] using hGroup)

/-- Eight large exterior factors occupy one place in a short tail bound. -/
theorem far_eight_grouped_tail_cap {P C D : Finset ℕ} {j L : ℕ}
    (hCP : C ⊆ P) (hCount : (P \ C).card ≤ 18)
    (hEight : ((P \ C).filter fun p => 10 ^ 45 < p).card = 8)
    (hDP : D ⊆ P) (hDCard : D.card = C.card + j) (_hj : j ≤ 10)
    (hShort : ∀ p ∈ D \ C, p ≤ 10 ^ 45) (hL : 0 < L) (hLHi : L ≤ 10 ^ 44)
    (hFloor : ∀ p ∈ P \ D, L ≤ p) :
    (∏ p ∈ P \ D, W p) ≤ W L ^ (11 - j) :=
  grouped_exterior_tail_cap (H := (P \ C).filter fun p => 10 ^ 45 < p) (k := 8) (B := 10 ^ 45)
    hCP hCount (Finset.filter_subset _ _) hEight
    (fun _ hp => (Finset.mem_filter.mp hp).2) hDP hDCard hShort (by decide) hL hFloor
    ((by decide +kernel : W (10 ^ 45) ^ 8 ≤ W (10 ^ 44)).trans
      (weight_antitone_of_pos hL hLHi))

#print axioms grouped_exterior_tail_cap
#print axioms far_eight_grouped_tail_cap

end OMA.Erdos1052Z11FarEightTailCap
