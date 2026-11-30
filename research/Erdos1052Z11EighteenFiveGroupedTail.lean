import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EighteenFiveGroupedTail

open scoped BigOperators
open private W from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private abundance_tail_le_pow_of_grouped_weights from Erdos1052Z11AbundanceTailWithFourLarge

set_option exponentiation.threshold 512

/-- Five large exteriors save four factors after a short prefix. -/
theorem eighteen_five_grouped_tail_cap {T U : Finset ℕ} {j L : ℕ}
    (hCount : T.card ≤ 18) (hFive : 5 ≤ (T.filter fun p => 10 ^ 45 < p).card)
    (hU : U ⊆ T) (hUCard : U.card = j) (hShort : ∀ p ∈ U, p ≤ 10 ^ 45)
    (hL : 0 < L) (hLHi : L ≤ 10 ^ 44) (hFloor : ∀ p ∈ T \ U, L ≤ p) :
    (∏ p ∈ T \ U, W p) ≤ W L ^ (14 - j) := by
  obtain ⟨H, hH, hHCard⟩ := Finset.exists_subset_card_eq hFive
  have hAfter : H ⊆ T \ U := by
    intro p hp
    obtain ⟨hpT, hpBig⟩ := Finset.mem_filter.mp (hH hp)
    exact Finset.mem_sdiff.mpr ⟨hpT, fun hpU => hpBig.not_ge (hShort p hpU)⟩
  have hBudget : (T \ U).card + 1 ≤ (14 - j) + H.card := by
    have hUSplit := Finset.card_sdiff_add_card_eq_card hU
    have hTailCount := Finset.card_le_card hAfter
    omega
  have hBig (p : ℕ) (hp : p ∈ H) : (10 : ℕ) ^ 45 ≤ p :=
    (Finset.mem_filter.mp (hH hp)).2.le
  refine abundance_tail_le_pow_of_grouped_weights hAfter hBudget hBig (by decide) hL hFloor ?_
  rw [hHCard]
  exact (by decide +kernel : W (10 ^ 45) ^ 5 ≤ W (10 ^ 44)).trans
    (weight_antitone_of_pos hL hLHi)

/-- A close prime in the prefix consumes one place in the same count. -/
theorem near_eighteen_five_grouped_tail_cap {P C A : Finset ℕ} {c j L : ℕ}
    (hCount : (P \ C).card ≤ 18) (hFive : 5 ≤ ((P \ C).filter fun p => 10 ^ 45 < p).card)
    (hc : c ∈ P \ C) (hcSmall : c ≤ 10 ^ 45)
    (hDA : insert c C ⊆ A) (hAP : A ⊆ P) (hACard : A.card = (insert c C).card + j)
    (hShort : ∀ p ∈ A \ insert c C, p ≤ 10 ^ 45) (hL : 0 < L) (hLHi : L ≤ 10 ^ 44)
    (hFloor : ∀ p ∈ P \ A, L ≤ p) : (∏ p ∈ P \ A, W p) ≤ W L ^ (13 - j) := by
  have hCA : C ⊆ A := (Finset.subset_insert c C).trans hDA
  have hU : A \ C ⊆ P \ C := by
    intro p hp
    obtain ⟨hpA, hpC⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨hAP hpA, hpC⟩
  have hUCard : (A \ C).card = j + 1 := by
    have hDCard := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hc).2
    have hSplit := Finset.card_sdiff_add_card_eq_card hCA
    omega
  have hUSmall : ∀ p ∈ A \ C, p ≤ 10 ^ 45 := by
    intro p hp
    obtain ⟨hpA, hpC⟩ := Finset.mem_sdiff.mp hp
    rcases eq_or_ne p c with rfl | hpc
    · exact hcSmall
    · exact hShort p (Finset.mem_sdiff.mpr ⟨hpA, fun hpD => (Finset.mem_insert.mp hpD).elim hpc hpC⟩)
  have hTail : (P \ C) \ (A \ C) = P \ A := by
    ext p
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hpP, hpC⟩, hpU⟩
      exact ⟨hpP, fun hpA => hpU ⟨hpA, hpC⟩⟩
    · rintro ⟨hpP, hpA⟩
      exact ⟨⟨hpP, fun hpC => hpA (hCA hpC)⟩, fun hpU => hpA hpU.1⟩
  have hFloor' : ∀ p ∈ (P \ C) \ (A \ C), L ≤ p := by
    rw [hTail]
    exact hFloor
  have hBound := eighteen_five_grouped_tail_cap hCount hFive hU hUCard hUSmall hL hLHi hFloor'
  simpa only [hTail, show 14 - (j + 1) = 13 - j by omega] using hBound

#print axioms eighteen_five_grouped_tail_cap
#print axioms near_eighteen_five_grouped_tail_cap

end OMA.Erdos1052Z11EighteenFiveGroupedTail
