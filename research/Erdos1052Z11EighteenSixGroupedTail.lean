import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EighteenSixGroupedTail

open scoped BigOperators
open private W from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private abundance_tail_le_pow_of_grouped_weights from Erdos1052Z11AbundanceTailWithFourLarge

set_option exponentiation.threshold 512

/-- Six large exteriors save five factors after a prefix that includes a close prime. -/
theorem near_eighteen_six_grouped_tail_cap {P C A H : Finset ℕ} {c j L : ℕ}
    (hCount : (P \ C).card ≤ 18) (hH : H ⊆ P \ C) (hHCard : H.card = 6)
    (hBig : ∀ p ∈ H, 10 ^ 47 < p) (hc : c ∈ P \ C) (hcSmall : c < 10 ^ 47)
    (hDA : insert c C ⊆ A) (hAP : A ⊆ P) (hACard : A.card = (insert c C).card + j)
    (hShort : ∀ p ∈ A \ insert c C, p < 10 ^ 47) (hL : 0 < L) (hLHi : L ≤ 10 ^ 46)
    (hFloor : ∀ p ∈ P \ A, L ≤ p) : (∏ p ∈ P \ A, W p) ≤ W L ^ (12 - j) := by
  have hCA : C ⊆ A := (Finset.subset_insert c C).trans hDA
  have hCP : C ⊆ P := hCA.trans hAP
  have hAfter : H ⊆ P \ A := by
    intro p hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hH hp)
    refine Finset.mem_sdiff.mpr ⟨hpP, fun hpA => ?_⟩
    by_cases hpD : p ∈ insert c C
    · obtain heq | hpC' := Finset.mem_insert.mp hpD
      · exact hcSmall.not_ge (heq ▸ (hBig p hp).le)
      · exact hpC hpC'
    · exact (hShort p (Finset.mem_sdiff.mpr ⟨hpA, hpD⟩)).not_ge (hBig p hp).le
  have hBudget : (P \ A).card + 1 ≤ (12 - j) + H.card := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hCP
    have hASplit := Finset.card_sdiff_add_card_eq_card hAP
    have hDCard := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hc).2
    have hSix := Finset.card_le_card hAfter
    omega
  refine abundance_tail_le_pow_of_grouped_weights hAfter hBudget
    (fun p hp => (hBig p hp).le) (by decide) hL hFloor ?_
  rw [hHCard]
  exact (by decide +kernel : W (10 ^ 47) ^ 6 ≤ W (10 ^ 46)).trans
    (weight_antitone_of_pos hL hLHi)

#print axioms near_eighteen_six_grouped_tail_cap

end OMA.Erdos1052Z11EighteenSixGroupedTail
