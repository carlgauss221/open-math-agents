import Erdos1052Z11SingleExteriorGap
import Erdos1052Z11LargeTailAbundanceGap

namespace OMA.Erdos1052Z11AbundanceTailWithFourLarge

open scoped BigOperators
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private weight_pow_le_linear from Erdos1052Z11LargeTailAbundanceGap

private theorem weight_product_le_of_floor {S : Finset ℕ} {L : ℕ}
    (hL : 0 < L) (hFloor : ∀ p ∈ S, L ≤ p) : (∏ p ∈ S, W p) ≤ W L ^ S.card := calc
  _ ≤ ∏ _p ∈ S, W L := Finset.prod_le_prod (fun p _ => zero_le_one.trans (weight_one p))
    (fun p hp => weight_antitone_of_pos hL (hFloor p hp))
  _ = _ := Finset.prod_const _

private theorem abundance_tail_le_pow_of_grouped_weights {Q H : Finset ℕ} {B L k : ℕ}
    (hH : H ⊆ Q) (hCard : Q.card + 1 ≤ k + H.card)
    (hBig : ∀ p ∈ H, B ≤ p) (hB : 0 < B) (hL : 0 < L)
    (hFloor : ∀ p ∈ Q, L ≤ p) (hGroup : W B ^ H.card ≤ W L) :
    (∏ p ∈ Q, W p) ≤ W L ^ k := by
  have hNonneg (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hLarge : (∏ p ∈ H, W p) ≤ W L := (weight_product_le_of_floor hB hBig).trans hGroup
  have hOther : (∏ p ∈ Q \ H, W p) ≤ W L ^ (Q \ H).card :=
    weight_product_le_of_floor hL fun p hp => hFloor p (Finset.mem_sdiff.mp hp).1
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

/-- Four large weights can be absorbed into a fixed multiplicative correction. -/
theorem abundance_tail_le_pow_of_four_large_with_correction {Q H : Finset ℕ} {L k : ℕ}
    (hH : H ⊆ Q) (hHCard : H.card = 4) (hCard : Q.card ≤ k + 4)
    (hBig : ∀ p ∈ H, 10 ^ 39 ≤ p) (hL : 0 < L) (hFloor : ∀ p ∈ Q, L ≤ p) :
    (∏ p ∈ Q, W p) ≤ W L ^ k * ((1 : ℚ) + 1 / 10 ^ 38) := by
  have hLarge : (∏ p ∈ H, W p) ≤ (1 : ℚ) + 1 / 10 ^ 38 := calc
    _ ≤ W (10 ^ 39) ^ H.card := weight_product_le_of_floor (by decide) hBig
    _ = W (10 ^ 39) ^ 4 := by rw [hHCard]
    _ ≤ _ := by decide +kernel
  have hOtherCard : (Q \ H).card ≤ k := by
    have hSize := Finset.card_sdiff_add_card_eq_card hH
    omega
  have hOther : (∏ p ∈ Q \ H, W p) ≤ W L ^ k := calc
    _ ≤ W L ^ (Q \ H).card :=
      weight_product_le_of_floor hL fun p hp => hFloor p (Finset.mem_sdiff.mp hp).1
    _ ≤ _ := pow_le_pow_right₀ (weight_one L) hOtherCard
  rw [← Finset.prod_sdiff hH]
  exact mul_le_mul hOther hLarge
    (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p))
    (pow_nonneg (zero_le_one.trans (weight_one L)) _)

private theorem weight_pow_succ_with_gap_le {x k : ℕ} (hx : 0 < x) (hk : 0 < k) :
    W (x + 1) ^ k * (1 + 1 / ((x : ℚ) * ((x : ℚ) + 2))) ≤ W x ^ k := by
  have hxq : (0 : ℚ) < x := Nat.cast_pos.mpr hx
  have hStep : W (x + 1) * (1 + 1 / ((x : ℚ) * ((x : ℚ) + 2))) = W x := by
    unfold W
    push_cast
    have hx1Pos : (0 : ℚ) < (x : ℚ) + 1 := by positivity
    have hx2Pos : (0 : ℚ) < (x : ℚ) + 2 := by positivity
    field_simp [hxq.ne', hx1Pos.ne', hx2Pos.ne']
    ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ (W (x + 1)) k, pow_succ (W x) k, mul_assoc, hStep]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (weight_one _))
      (weight_antitone_of_pos hx (Nat.le_succ x)) k)
    (zero_le_one.trans (weight_one x))

/-- Distinct tail factors leave room for the four large weights when their
combined correction fits in one step between consecutive floor weights. -/
theorem abundance_tail_le_pow_of_four_distinct_slack {Q H : Finset ℕ} {L k K : ℕ}
    (hH : H ⊆ Q) (hHCard : H.card = 4) (hCard : Q.card ≤ k + 4)
    (hBig : ∀ p ∈ H, K ≤ p) (hL : 0 < L) (hK : 0 < K) (hk : 2 ≤ k)
    (hFloor : ∀ p ∈ Q, L ≤ p) (hScale : 15 * (L * (L + 2)) ≤ K) :
    (∏ p ∈ Q, W p) ≤ W L ^ k := by
  let S := Q \ H
  have hSCard : S.card ≤ k := by
    have hSize : S.card + H.card = Q.card := Finset.card_sdiff_add_card_eq_card hH
    omega
  have hNonneg (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hSuccFloor (p : ℕ) (hp : p ∈ S.erase L) : L + 1 ≤ p := by
    obtain ⟨hpNe, hpS⟩ := Finset.mem_erase.mp hp
    have hpLe := hFloor p (Finset.mem_sdiff.mp hpS).1
    omega
  have hExp : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have hOther : (∏ p ∈ S, W p) ≤ W L * W (L + 1) ^ (k - 1) := by
    by_cases hMem : L ∈ S
    · have hEraseCard : (S.erase L).card ≤ k - 1 := by
        have hEraseSize := Finset.card_erase_add_one hMem
        omega
      rw [← Finset.mul_prod_erase S W hMem]
      apply mul_le_mul_of_nonneg_left _ (hNonneg L)
      exact (weight_product_le_of_floor (Nat.zero_lt_succ L) hSuccFloor).trans
        (pow_le_pow_right₀ (weight_one (L + 1)) hEraseCard)
    · have hAll (p : ℕ) (hp : p ∈ S) : L + 1 ≤ p :=
        hSuccFloor p (Finset.mem_erase.mpr ⟨fun hEq => hMem (hEq ▸ hp), hp⟩)
      calc
        _ ≤ W (L + 1) ^ S.card := weight_product_le_of_floor (Nat.zero_lt_succ L) hAll
        _ ≤ W (L + 1) ^ k := pow_le_pow_right₀ (weight_one (L + 1)) hSCard
        _ = W (L + 1) * W (L + 1) ^ (k - 1) := by rw [← pow_succ', hExp]
        _ ≤ W L * W (L + 1) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (weight_antitone_of_pos hL (Nat.le_succ L))
            (pow_nonneg (hNonneg _) _)
  let A : ℚ := (L : ℚ) * ((L : ℚ) + 2)
  have hAPos : 0 < A := by dsimp only [A]; positivity
  have hKPos : (0 : ℚ) < K := Nat.cast_pos.mpr hK
  have hScaleRat : 15 * A ≤ (K : ℚ) := by
    dsimp only [A]
    exact_mod_cast hScale
  have hLarge : (∏ p ∈ H, W p) ≤ 1 + 1 / A := calc
    _ ≤ W K ^ H.card := weight_product_le_of_floor hK hBig
    _ = W K ^ 4 := by rw [hHCard]
    _ ≤ 1 + 15 / (K : ℚ) := by
      simpa only [show (2 : ℚ) ^ 4 - 1 = 15 by norm_num] using weight_pow_le_linear hK 4
    _ ≤ 1 + 1 / A :=
      add_le_add_right ((div_le_div_iff₀ hKPos hAPos).mpr (by simpa only [one_mul] using hScaleRat)) 1
  calc
    _ = (∏ p ∈ S, W p) * (∏ p ∈ H, W p) := (Finset.prod_sdiff hH).symm
    _ ≤ (W L * W (L + 1) ^ (k - 1)) * (1 + 1 / A) :=
      mul_le_mul hOther hLarge (Finset.prod_nonneg fun p _ => hNonneg p)
        (mul_nonneg (hNonneg _) (pow_nonneg (hNonneg _) _))
    _ ≤ W L * W L ^ (k - 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (weight_pow_succ_with_gap_le hL (by omega)) (hNonneg L)
    _ = W L ^ k := by rw [← pow_succ', hExp]

#print axioms abundance_tail_le_pow_of_large_group
#print axioms abundance_tail_le_pow_of_four_large
#print axioms abundance_tail_le_pow_of_three_large
#print axioms abundance_tail_le_pow_of_three_large_at_eleventh_cut
#print axioms abundance_tail_le_pow_of_five_large
#print axioms abundance_tail_le_pow_of_five_large_at_eleventh_cut
#print axioms abundance_tail_le_pow_of_four_large_with_correction
#print axioms abundance_tail_le_pow_of_four_distinct_slack

end OMA.Erdos1052Z11AbundanceTailWithFourLarge
