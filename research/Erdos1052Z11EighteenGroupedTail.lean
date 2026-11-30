import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EighteenGroupedTail

open scoped BigOperators
open private W from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private abundance_tail_le_pow_of_grouped_weights from Erdos1052Z11AbundanceTailWithFourLarge

set_option exponentiation.threshold 512

/-- Four exterior weights that fit under one floor weight save three places
beyond a prefix disjoint from those four factors. -/
theorem eighteen_grouped_tail_cap_of_weights {T U H : Finset ℕ} {j B L : ℕ}
    (hCount : T.card ≤ 18) (hH : H ⊆ T) (hHCard : H.card = 4)
    (hBig : ∀ p ∈ H, B ≤ p) (hU : U ⊆ T) (hUCard : U.card = j)
    (hShort : ∀ p ∈ U, p < B) (hB : 0 < B) (hL : 0 < L)
    (hFloor : ∀ p ∈ T \ U, L ≤ p) (hGroup : W B ^ 4 ≤ W L) :
    (∏ p ∈ T \ U, W p) ≤ W L ^ (15 - j) := by
  have hHAfter : H ⊆ T \ U := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hH hp, fun hpU => (hShort p hpU).not_ge (hBig p hp)⟩
  have hAfterCard : (T \ U).card + 1 ≤ (15 - j) + H.card := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hU
    have hFour := Finset.card_le_card hHAfter
    omega
  exact abundance_tail_le_pow_of_grouped_weights hHAfter hAfterCard hBig hB hL hFloor
    (by simpa only [hHCard] using hGroup)

private theorem four_weights_at_e45_le {L : ℕ} (hL : 0 < L) (hLHi : L ≤ 10 ^ 44) :
    W (10 ^ 45) ^ 4 ≤ W L :=
  (by decide +kernel : W (10 ^ 45) ^ 4 ≤ W (10 ^ 44)).trans
    (weight_antitone_of_pos hL hLHi)

/-- Four exteriors above \(10^{45}\) fit under a floor weight through \(10^{44}\). -/
theorem eighteen_grouped_tail_cap {T U H : Finset ℕ} {j L : ℕ}
    (hCount : T.card ≤ 18) (hH : H ⊆ T) (hHCard : H.card = 4)
    (hBig : ∀ p ∈ H, 10 ^ 45 < p) (hU : U ⊆ T) (hUCard : U.card = j)
    (hShort : ∀ p ∈ U, p < 10 ^ 45) (hL : 0 < L) (hLHi : L ≤ 10 ^ 44)
    (hFloor : ∀ p ∈ T \ U, L ≤ p) :
    (∏ p ∈ T \ U, W p) ≤ W L ^ (15 - j) :=
  eighteen_grouped_tail_cap_of_weights hCount hH hHCard (fun p hp => (hBig p hp).le)
    hU hUCard hShort (by decide +kernel) hL hFloor (four_weights_at_e45_le hL hLHi)

/-- Apply the exterior estimate to a prefix containing the core. -/
theorem eighteen_grouped_tail_cap_after_core_of_weights {P C A H : Finset ℕ} {j B L : ℕ}
    (hCount : (P \ C).card ≤ 18) (hH : H ⊆ P \ C) (hHCard : H.card = 4)
    (hBig : ∀ p ∈ H, B ≤ p) (hCA : C ⊆ A) (hAP : A ⊆ P)
    (hACard : A.card = C.card + j) (hShort : ∀ p ∈ A \ C, p < B)
    (hB : 0 < B) (hL : 0 < L) (hFloor : ∀ p ∈ P \ A, L ≤ p)
    (hGroup : W B ^ 4 ≤ W L) : (∏ p ∈ P \ A, W p) ≤ W L ^ (15 - j) := by
  have hU : A \ C ⊆ P \ C := by
    intro p hp
    obtain ⟨hpA, hpC⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨hAP hpA, hpC⟩
  have hUCard : (A \ C).card = j := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hCA
    omega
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
  rw [← hTail]
  exact eighteen_grouped_tail_cap_of_weights hCount hH hHCard hBig hU hUCard hShort
    hB hL hFloor' hGroup

/-- Adjoining a short close prime before the next \(j\) exteriors consumes
one more place in the same budget. -/
theorem near_eighteen_grouped_tail_cap_of_weights {P C A H : Finset ℕ} {c j B L : ℕ}
    (hCount : (P \ C).card ≤ 18) (hH : H ⊆ P \ C) (hHCard : H.card = 4)
    (hBig : ∀ p ∈ H, B ≤ p) (hc : c ∈ P \ C) (hcSmall : c < B)
    (hDA : insert c C ⊆ A) (hAP : A ⊆ P) (hACard : A.card = (insert c C).card + j)
    (hShort : ∀ p ∈ A \ insert c C, p < B) (hB : 0 < B) (hL : 0 < L)
    (hFloor : ∀ p ∈ P \ A, L ≤ p) (hGroup : W B ^ 4 ≤ W L) :
    (∏ p ∈ P \ A, W p) ≤ W L ^ (14 - j) := by
  have hCA : C ⊆ A := (Finset.subset_insert c C).trans hDA
  have hCoreSize : A.card = C.card + (j + 1) := by
    have hDCard := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hc).2
    omega
  have hCoreShort : ∀ p ∈ A \ C, p < B := by
    intro p hp
    obtain ⟨hpA, hpC⟩ := Finset.mem_sdiff.mp hp
    rcases eq_or_ne p c with rfl | hpNe
    · exact hcSmall
    · exact hShort p (Finset.mem_sdiff.mpr ⟨hpA, fun hpD =>
        (Finset.mem_insert.mp hpD).elim hpNe hpC⟩)
  have hBound := eighteen_grouped_tail_cap_after_core_of_weights hCount hH hHCard hBig
    hCA hAP hCoreSize hCoreShort hB hL hFloor hGroup
  simpa only [show 15 - (j + 1) = 14 - j by omega] using hBound

/-- The close-prime tail bound at the concrete \(10^{44}\) floor cutoff. -/
theorem near_eighteen_grouped_tail_cap {P C A H : Finset ℕ} {c j L : ℕ}
    (hCount : (P \ C).card ≤ 18) (hH : H ⊆ P \ C) (hHCard : H.card = 4)
    (hBig : ∀ p ∈ H, 10 ^ 45 < p) (hc : c ∈ P \ C) (hcSmall : c < 10 ^ 45)
    (hDA : insert c C ⊆ A) (hAP : A ⊆ P) (hACard : A.card = (insert c C).card + j)
    (hShort : ∀ p ∈ A \ insert c C, p < 10 ^ 45) (hL : 0 < L) (hLHi : L ≤ 10 ^ 44)
    (hFloor : ∀ p ∈ P \ A, L ≤ p) : (∏ p ∈ P \ A, W p) ≤ W L ^ (14 - j) :=
  near_eighteen_grouped_tail_cap_of_weights hCount hH hHCard (fun p hp => (hBig p hp).le)
    hc hcSmall hDA hAP hACard hShort (by decide +kernel) hL hFloor (four_weights_at_e45_le hL hLHi)

/-- A larger prime threshold covers every floor up to \(10^{45}\). -/
theorem four_weights_at_five_e45_le {L : ℕ} (hL : 0 < L) (hLHi : L ≤ 10 ^ 45) :
    W (5 * 10 ^ 45) ^ 4 ≤ W L :=
  (by decide +kernel : W (5 * 10 ^ 45) ^ 4 ≤ W (10 ^ 45)).trans
    (weight_antitone_of_pos hL hLHi)

#print axioms eighteen_grouped_tail_cap_of_weights
#print axioms eighteen_grouped_tail_cap
#print axioms eighteen_grouped_tail_cap_after_core_of_weights
#print axioms near_eighteen_grouped_tail_cap_of_weights
#print axioms near_eighteen_grouped_tail_cap
#print axioms four_weights_at_five_e45_le

end OMA.Erdos1052Z11EighteenGroupedTail
