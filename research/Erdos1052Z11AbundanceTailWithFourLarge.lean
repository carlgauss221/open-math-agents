import Erdos1052Z11SingleExteriorGap

namespace OMA.Erdos1052Z11AbundanceTailWithFourLarge

open scoped BigOperators
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap

/-- Four sufficiently large factors together contribute at most the weight at the floor. -/
theorem abundance_tail_le_pow_of_four_large {Q H : Finset ℕ} {L k : ℕ}
    (hH : H ⊆ Q) (hHCard : H.card = 4) (hCard : Q.card ≤ k + 2)
    (hBig : ∀ p ∈ H, 10 ^ 39 ≤ p) (hL : 0 < L) (hLHi : L ≤ 10 ^ 30)
    (hFloor : ∀ p ∈ Q, L ≤ p) :
    (∏ p ∈ Q, W p) ≤ W L ^ k := by
  have hNonneg (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hLarge : (∏ p ∈ H, W p) ≤ W L := calc
    _ ≤ ∏ _p ∈ H, W (10 ^ 39) :=
      Finset.prod_le_prod (fun p _ => hNonneg p)
        (fun p hp => weight_antitone_of_pos (by decide : 0 < (10 : ℕ) ^ 39) (hBig p hp))
    _ = W (10 ^ 39) ^ 4 := by rw [Finset.prod_const, hHCard]
    _ ≤ W (10 ^ 30) := by decide +kernel
    _ ≤ W L := weight_antitone_of_pos hL hLHi
  have hOther : (∏ p ∈ Q \ H, W p) ≤ W L ^ (Q \ H).card := calc
    _ ≤ ∏ _p ∈ Q \ H, W L :=
      Finset.prod_le_prod (fun p _ => hNonneg p)
        (fun p hp => weight_antitone_of_pos hL (hFloor p (Finset.mem_sdiff.mp hp).1))
    _ = W L ^ (Q \ H).card := Finset.prod_const _
  have hCount : (Q \ H).card + 1 ≤ k := by
    have hSize := Finset.card_sdiff_add_card_eq_card hH
    omega
  calc
    _ = (∏ p ∈ Q \ H, W p) * (∏ p ∈ H, W p) := (Finset.prod_sdiff hH).symm
    _ ≤ W L ^ (Q \ H).card * W L :=
      mul_le_mul hOther hLarge (Finset.prod_nonneg fun p _ => hNonneg p)
        (pow_nonneg (hNonneg L) _)
    _ = W L ^ ((Q \ H).card + 1) := (pow_succ _ _).symm
    _ ≤ W L ^ k := pow_le_pow_right₀ (weight_one L) hCount

end OMA.Erdos1052Z11AbundanceTailWithFourLarge
