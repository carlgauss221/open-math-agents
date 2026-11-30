import Erdos1052Z11SingleExteriorGap

namespace OMA.Erdos1052Z11AbundanceTailWithFourLarge

open scoped BigOperators
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap

private theorem abundance_tail_le_pow_of_grouped_weights {Q H : Finset ℕ} {B L k : ℕ}
    (hH : H ⊆ Q) (hCard : Q.card + 1 ≤ k + H.card)
    (hBig : ∀ p ∈ H, B ≤ p) (hB : 0 < B) (hL : 0 < L)
    (hFloor : ∀ p ∈ Q, L ≤ p) (hGroup : W B ^ H.card ≤ W L) :
    (∏ p ∈ Q, W p) ≤ W L ^ k := by
  have hNonneg (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hLarge : (∏ p ∈ H, W p) ≤ W L := calc
    _ ≤ ∏ _p ∈ H, W B := Finset.prod_le_prod (fun p _ => hNonneg p)
      (fun p hp => weight_antitone_of_pos hB (hBig p hp))
    _ = W B ^ H.card := Finset.prod_const _
    _ ≤ W L := hGroup
  have hOther : (∏ p ∈ Q \ H, W p) ≤ W L ^ (Q \ H).card := calc
    _ ≤ ∏ _p ∈ Q \ H, W L := Finset.prod_le_prod (fun p _ => hNonneg p)
      (fun p hp => weight_antitone_of_pos hL (hFloor p (Finset.mem_sdiff.mp hp).1))
    _ = W L ^ (Q \ H).card := Finset.prod_const _
  have hCount : (Q \ H).card + 1 ≤ k := by
    have hSize := Finset.card_sdiff_add_card_eq_card hH
    omega
  calc
    _ = (∏ p ∈ Q \ H, W p) * (∏ p ∈ H, W p) := (Finset.prod_sdiff hH).symm
    _ ≤ W L ^ (Q \ H).card * W L := mul_le_mul hOther hLarge
      (Finset.prod_nonneg fun p _ => hNonneg p) (pow_nonneg (hNonneg L) _)
    _ = W L ^ ((Q \ H).card + 1) := (pow_succ _ _).symm
    _ ≤ W L ^ k := pow_le_pow_right₀ (weight_one L) hCount

/-- A group of at least three weights fitting under one floor weight saves two places. -/
theorem abundance_tail_le_pow_of_large_group {Q H : Finset ℕ} {B L k : ℕ}
    (hH : H ⊆ Q) (hHCard : 3 ≤ H.card) (hCard : Q.card ≤ k + 2)
    (hBig : ∀ p ∈ H, B ≤ p) (hB : 0 < B) (hL : 0 < L)
    (hFloor : ∀ p ∈ Q, L ≤ p) (hGroup : W B ^ H.card ≤ W L) :
    (∏ p ∈ Q, W p) ≤ W L ^ k :=
  abundance_tail_le_pow_of_grouped_weights hH (by omega) hBig hB hL hFloor hGroup

/-- Four sufficiently large factors together contribute at most the weight at the floor. -/
theorem abundance_tail_le_pow_of_four_large {Q H : Finset ℕ} {L k : ℕ}
    (hH : H ⊆ Q) (hHCard : H.card = 4) (hCard : Q.card ≤ k + 2)
    (hBig : ∀ p ∈ H, 10 ^ 39 ≤ p) (hL : 0 < L) (hLHi : L ≤ 10 ^ 30)
    (hFloor : ∀ p ∈ Q, L ≤ p) :
    (∏ p ∈ Q, W p) ≤ W L ^ k := by
  refine abundance_tail_le_pow_of_large_group hH (by omega) hCard hBig (by decide) hL hFloor ?_
  rw [hHCard]
  exact (by decide +kernel : W (10 ^ 39) ^ 4 ≤ W (10 ^ 30)).trans
    (weight_antitone_of_pos hL hLHi)

/-- Three factors above the original large-prime floor suffice for the tenth-prime cut. -/
theorem abundance_tail_le_pow_of_three_large {Q H : Finset ℕ} {L k : ℕ}
    (hH : H ⊆ Q) (hHCard : H.card = 3) (hCard : Q.card ≤ k + 2)
    (hBig : ∀ p ∈ H, 10 ^ 39 ≤ p) (hL : 0 < L) (hLHi : L ≤ 10 ^ 30)
    (hFloor : ∀ p ∈ Q, L ≤ p) :
    (∏ p ∈ Q, W p) ≤ W L ^ k := by
  refine abundance_tail_le_pow_of_large_group hH (by omega) hCard hBig (by decide) hL hFloor ?_
  rw [hHCard]
  exact (by decide +kernel : W (10 ^ 39) ^ 3 ≤ W (10 ^ 30)).trans
    (weight_antitone_of_pos hL hLHi)

/-- Three factors above the amplified floor also suffice at the eleventh-prime cut. -/
theorem abundance_tail_le_pow_of_three_large_at_eleventh_cut {Q H : Finset ℕ} {k : ℕ}
    (hH : H ⊆ Q) (hHCard : H.card = 3) (hCard : Q.card ≤ k + 2)
    (hBig : ∀ p ∈ H, 4 * 10 ^ 60 ≤ p) (hFloor : ∀ p ∈ Q, 5 * 10 ^ 59 ≤ p) :
    (∏ p ∈ Q, W p) ≤ W (5 * 10 ^ 59) ^ k := by
  refine abundance_tail_le_pow_of_large_group hH (by omega) hCard hBig
    (by decide) (by decide) hFloor ?_
  rw [hHCard]
  decide +kernel

/-- Five large factors together contribute at most one weight at the floor. -/
theorem abundance_tail_le_pow_of_five_large {Q H : Finset ℕ} {L k : ℕ}
    (hH : H ⊆ Q) (hHCard : H.card = 5) (hCard : Q.card ≤ k + 4)
    (hBig : ∀ p ∈ H, 10 ^ 39 ≤ p) (hL : 0 < L) (hLHi : L ≤ 10 ^ 30)
    (hFloor : ∀ p ∈ Q, L ≤ p) :
    (∏ p ∈ Q, W p) ≤ W L ^ k := by
  refine abundance_tail_le_pow_of_grouped_weights hH (by omega) hBig (by decide) hL hFloor ?_
  rw [hHCard]
  exact (by decide +kernel : W (10 ^ 39) ^ 5 ≤ W (10 ^ 30)).trans
    (weight_antitone_of_pos hL hLHi)

/-- Five large factors at the eleventh-prime cut leave at most one other weight. -/
theorem abundance_tail_le_pow_of_five_large_at_eleventh_cut {Q H : Finset ℕ}
    (hH : H ⊆ Q) (hHCard : H.card = 5) (hCard : Q.card ≤ 6)
    (hBig : ∀ p ∈ H, 4 * 10 ^ 60 ≤ p) (hFloor : ∀ p ∈ Q, 5 * 10 ^ 59 ≤ p) :
    (∏ p ∈ Q, W p) ≤ W (5 * 10 ^ 59) ^ 2 := by
  refine abundance_tail_le_pow_of_grouped_weights hH (by omega) hBig
    (by decide) (by decide) hFloor ?_
  rw [hHCard]
  decide +kernel

end OMA.Erdos1052Z11AbundanceTailWithFourLarge
