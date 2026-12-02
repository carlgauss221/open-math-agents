import Erdos1052Z11MixedDenominatorGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11MixedDenominatorFourFactorProduct

open scoped BigOperators
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix_of_scale_of_card)
open private W from Erdos1052Z11Without240283

/-- Prefixes with successive power bounds give a cap
for the product of any subcollection, using its largest possible ranks. -/
private theorem prod_le_of_dense_prefixes {D E : Finset ℕ} {L r : ℕ}
    (hDCard : D.card = r) (hED : E ⊆ D)
    (hPrefix : ∀ k ≤ r, ∃ U ⊆ D, U.card = k ∧ ∀ p ∈ U, p < L ^ (2 ^ (k - 1))) :
    (∏ p ∈ E, p) ≤ L ^ (2 ^ r - 2 ^ (r - E.card)) := by
  generalize hk : E.card = k
  induction k generalizing E with
  | zero => simp [Finset.card_eq_zero.mp hk]
  | succ k ih =>
    have hSize := Finset.card_le_card hED
    obtain ⟨U, hUD, hUCard, hUSmall⟩ := hPrefix (r - k) (by omega)
    have hMeet : (E ∩ U).Nonempty := by
      by_contra hEmpty
      have hDis : Disjoint E U := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
      have hCard := Finset.card_le_card (Finset.union_subset hED hUD)
      rw [Finset.card_union_of_disjoint hDis] at hCard
      omega
    obtain ⟨p, hp⟩ := hMeet
    obtain ⟨hpE, hpU⟩ := Finset.mem_inter.mp hp
    have hErase : (E.erase p).card = k := by
      rw [Finset.card_erase_of_mem hpE, hk]
      omega
    have hRest := ih ((Finset.erase_subset _ _).trans hED) hErase
    have hpBound : p ≤ L ^ (2 ^ (r - k.succ)) := by
      simpa only [show r - k - 1 = r - k.succ by omega] using (hUSmall p hpU).le
    have hPowSplit : (2 : ℕ) ^ (r - k) = 2 ^ (r - k.succ) * 2 := by
      conv_lhs => rw [show r - k = r - k.succ + 1 by omega, pow_succ]
    have hPowLe : (2 : ℕ) ^ (r - k) ≤ 2 ^ r :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hExponent : (2 : ℕ) ^ r - 2 ^ (r - k) + 2 ^ (r - k.succ) =
        2 ^ r - 2 ^ (r - k.succ) := by omega
    rw [← Finset.mul_prod_erase E (fun p : ℕ => p) hpE]
    calc
      _ ≤ L ^ (2 ^ (r - k.succ)) * L ^ (2 ^ r - 2 ^ (r - k)) :=
        Nat.mul_le_mul hpBound hRest
      _ = _ := by rw [mul_comm, ← pow_add, hExponent]

/-- A denominator beyond the last ranked prefix leaves `r` positions
with total subset weight given by the largest available rank exponents. -/
theorem mixed_denominator_factor_product_le_of_large_of_card {D E : Finset ℕ}
    {R : ℚ} {Q L r : ℕ} (hCard : D.card = r + 1) (hQ : Q ∈ D)
    (hLarge : L ^ (2 ^ (r - 1)) ≤ Q) (hE : E ⊆ D.erase Q)
    (hPos : ∀ p ∈ D, 0 < p) (hR : 0 ≤ R)
    (hScale : 2 * (2 ^ (r + 1) - 1) * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    (∏ p ∈ E, p) ≤ L ^ (2 ^ r - 2 ^ (r - E.card)) := by
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  have hEraseCard : (D.erase Q).card = r := by
    simp [Finset.card_erase_of_mem hQ, hCard]
  have hPrefixes (k : ℕ) (hk : k ≤ r) :
      ∃ U ⊆ D.erase Q, U.card = k ∧ ∀ p ∈ U, p < L ^ (2 ^ (k - 1)) := by
    obtain ⟨U, hUD, hUCard, hSmall, _⟩ :=
      exists_mixed_denominator_prefix_of_scale_of_card (d := r + 1) (k := k) hCard.le (by omega)
        hPos hR hScale hBalance
    have hCut : L ^ (2 ^ (k - 1)) ≤ L ^ (2 ^ (r - 1)) :=
      Nat.pow_le_pow_right hL (show (2 : ℕ) ^ (k - 1) ≤ 2 ^ (r - 1) from
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    refine ⟨U, ?_, hUCard, hSmall⟩
    intro p hp
    exact Finset.mem_erase.mpr ⟨fun hpQ =>
      ((hSmall p hp).trans_le hCut).not_ge (hpQ.symm ▸ hLarge), hUD hp⟩
  exact prod_le_of_dense_prefixes hEraseCard hE hPrefixes

/-- The remaining factors consume ranks among the denominators below a fixed large one. -/
theorem mixed_denominator_factor_product_le_of_large {D E : Finset ℕ}
    {R : ℚ} {Q L r : ℕ} (hCard : D.card = r + 1) (hr : r ≤ 8) (hQ : Q ∈ D)
    (hLarge : L ^ (2 ^ (r - 1)) ≤ Q) (hE : E ⊆ D.erase Q)
    (hPos : ∀ p ∈ D, 0 < p) (hR : 0 ≤ R)
    (hScale : 1022 * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    (∏ p ∈ E, p) ≤ L ^ (2 ^ r - 2 ^ (r - E.card)) := by
  have hPower : (2 : ℕ) ^ (r + 1) ≤ 2 ^ 9 :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hCoeff : 2 * ((2 : ℕ) ^ (r + 1) - 1) ≤ 1022 :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hPower 1)
  exact mixed_denominator_factor_product_le_of_large_of_card hCard hQ hLarge hE hPos hR
    ((Nat.mul_le_mul_right _ hCoeff).trans_lt hScale) hBalance

/-- A denominator beyond the eighth prefix leaves eight ranked positions
for a factor product. The exponent sums the largest available ranks. -/
theorem mixed_denominator_factor_product_le {D E : Finset ℕ}
    {R : ℚ} {Q L : ℕ} (hCard : D.card = 9) (hQ : Q ∈ D)
    (hLarge : L ^ 128 ≤ Q) (hE : E ⊆ D.erase Q)
    (hPos : ∀ p ∈ D, 0 < p) (hR : 0 ≤ R)
    (hScale : 1022 * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    (∏ p ∈ E, p) ≤ L ^ (2 ^ 8 - 2 ^ (8 - E.card)) := by
  exact mixed_denominator_factor_product_le_of_large (r := 8) hCard (by decide) hQ
    hLarge hE hPos hR hScale hBalance

/-- A denominator beyond the eighth prefix leaves at most the four ranks
with exponents 16, 32, 64 and 128 for a four-element product. -/
theorem mixed_denominator_four_factor_product_le {D E : Finset ℕ}
    {R : ℚ} {Q L : ℕ} (hCard : D.card = 9) (hQ : Q ∈ D)
    (hLarge : L ^ 128 ≤ Q) (hE : E ⊆ D.erase Q) (hECard : E.card ≤ 4)
    (hPos : ∀ p ∈ D, 0 < p) (hR : 0 ≤ R)
    (hScale : 1022 * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    (∏ p ∈ E, p) ≤ L ^ 240 := by
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  have hExp : (2 : ℕ) ^ 8 - 2 ^ (8 - E.card) ≤ 240 := by
    have hLo : (2 : ℕ) ^ 4 ≤ 2 ^ (8 - E.card) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    omega
  exact (mixed_denominator_factor_product_le hCard hQ hLarge hE hPos hR hScale hBalance).trans
    (Nat.pow_le_pow_right hL hExp)

#print axioms mixed_denominator_factor_product_le_of_large_of_card
#print axioms mixed_denominator_factor_product_le_of_large
#print axioms mixed_denominator_factor_product_le
#print axioms mixed_denominator_four_factor_product_le

end OMA.Erdos1052Z11MixedDenominatorFourFactorProduct
