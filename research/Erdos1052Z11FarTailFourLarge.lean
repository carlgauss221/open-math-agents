import Erdos1052Z11AbundanceTailWithFourLarge

namespace OMA.Erdos1052Z11FarTailFourLarge

open scoped BigOperators
open OMA.Erdos1052Z11AbundanceTailWithFourLarge (abundance_tail_le_pow_of_four_distinct_slack)
open private W from Erdos1052Z11Without240283

private theorem large_exteriors_in_tail {P C D H : Finset ℕ} {K : ℕ}
    (hH : H ⊆ P \ C) (hBig : ∀ p ∈ H, K ≤ p) (hSmall : ∀ p ∈ D \ C, p < K) :
    H ⊆ P \ D := by
  intro p hp
  obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hH hp)
  exact Finset.mem_sdiff.mpr ⟨hpP, fun hpD =>
    (hSmall p (Finset.mem_sdiff.mpr ⟨hpD, hpC⟩)).not_ge (hBig p hp)⟩

private theorem tail_card_after_prefix {P C D : Finset ℕ} {j : ℕ}
    (hCP : C ⊆ P) (hCount : (P \ C).card ≤ 16)
    (hD : D ⊆ P) (hDCard : D.card = C.card + j) :
    (P \ D).card ≤ (12 - j) + 4 := by
  have hExteriorSize := Finset.card_sdiff_add_card_eq_card hCP
  have hTailSize := Finset.card_sdiff_add_card_eq_card hD
  omega

/-- Four exterior factors above the short-prefix cutoff save four weights
in the tail up through the nine-prime prefix. -/
theorem far_short_tail_cap_from_four_large {P C H : Finset ℕ}
    (hCP : C ⊆ P) (hCount : (P \ C).card ≤ 16) (hH : H ⊆ P \ C)
    (hHCard : H.card = 4) (hHBig : ∀ p ∈ H, 10 ^ 62 ≤ p) :
    ∀ (D : Finset ℕ) (j L : ℕ), j ≤ 9 → D ⊆ P → D.card = C.card + j →
      (∀ p ∈ D \ C, p < 10 ^ 39) → 0 < L → L ≤ 10 ^ 30 →
      (∀ p ∈ P \ D, L ≤ p) → (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j) := by
  intro D j L hj hD hDCard hDSmall hL hLHi hFloor
  have hHAfter : H ⊆ P \ D :=
    large_exteriors_in_tail hH hHBig fun p hp => (hDSmall p hp).trans_le (by decide +kernel)
  have hScale : 15 * (L * (L + 2)) ≤ 10 ^ 62 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hLHi (Nat.add_le_add_right hLHi 2))).trans
      (by decide +kernel)
  exact abundance_tail_le_pow_of_four_distinct_slack hHAfter hHCard
    (tail_card_after_prefix hCP hCount hD hDCard) hHBig hL (by decide +kernel) (by omega) hFloor hScale

/-- A higher floor for the same four factors gives the two-weight bound
after the ten-prime prefix. -/
theorem far_eleventh_tail_cap_from_four_large {P C H D : Finset ℕ}
    (hCP : C ⊆ P) (hCount : (P \ C).card ≤ 16) (hH : H ⊆ P \ C)
    (hHCard : H.card = 4) (hHBig : ∀ p ∈ H, 10 ^ 122 ≤ p)
    (hD : D ⊆ P) (hDCard : D.card = C.card + 10)
    (hDSmall : ∀ p ∈ D \ C, p < 52 * 10 ^ 28)
    (hFloor : ∀ p ∈ P \ D, 5 * 10 ^ 59 ≤ p) :
    (∏ p ∈ P \ D, W p) ≤ W (5 * 10 ^ 59) ^ 2 := by
  have hHAfter : H ⊆ P \ D :=
    large_exteriors_in_tail hH hHBig fun p hp => (hDSmall p hp).trans_le (by decide +kernel)
  exact abundance_tail_le_pow_of_four_distinct_slack hHAfter hHCard
    (tail_card_after_prefix hCP hCount hD hDCard)
    hHBig (by decide +kernel) (by decide +kernel) (by decide) hFloor (by decide +kernel)

#print axioms far_short_tail_cap_from_four_large
#print axioms far_eleventh_tail_cap_from_four_large

end OMA.Erdos1052Z11FarTailFourLarge
