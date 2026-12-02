import Erdos1052Z11MixedDenominatorGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11MixedDenominatorFourFactorProduct

open scoped BigOperators
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix_of_scale)
open private W from Erdos1052Z11Without240283

/-- In eight positions, prefixes with successive power bounds give a cap
for the product of any subcollection, using its largest possible ranks. -/
private theorem prod_le_of_dense_prefixes {D E : Finset ℕ} {L : ℕ}
    (hDCard : D.card = 8) (hED : E ⊆ D)
    (hPrefix : ∀ k ≤ 8, ∃ U ⊆ D, U.card = k ∧ ∀ p ∈ U, p < L ^ (2 ^ (k - 1))) :
    (∏ p ∈ E, p) ≤ L ^ (2 ^ 8 - 2 ^ (8 - E.card)) := by
  generalize hk : E.card = k
  induction k generalizing E with
  | zero => simp [Finset.card_eq_zero.mp hk]
  | succ k ih =>
    have hSize := Finset.card_le_card hED
    obtain ⟨U, hUD, hUCard, hUSmall⟩ := hPrefix (8 - k) (by omega)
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
    have hpBound : p ≤ L ^ (2 ^ (8 - k.succ)) := by
      simpa only [show 8 - k - 1 = 8 - k.succ by omega] using (hUSmall p hpU).le
    have hPowSplit : (2 : ℕ) ^ (8 - k) = 2 ^ (8 - k.succ) * 2 := by
      conv_lhs => rw [show 8 - k = 8 - k.succ + 1 by omega, pow_succ]
    have hPowLe : (2 : ℕ) ^ (8 - k) ≤ 2 ^ 8 :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hExponent : (2 : ℕ) ^ 8 - 2 ^ (8 - k) + 2 ^ (8 - k.succ) =
        2 ^ 8 - 2 ^ (8 - k.succ) := by omega
    rw [← Finset.mul_prod_erase E (fun p : ℕ => p) hpE]
    calc
      _ ≤ L ^ (2 ^ (8 - k.succ)) * L ^ (2 ^ 8 - 2 ^ (8 - k)) :=
        Nat.mul_le_mul hpBound hRest
      _ = _ := by rw [mul_comm, ← pow_add, hExponent]

/-- A denominator beyond the eighth prefix leaves eight ranked positions
for a factor product. The exponent sums the largest available ranks. -/
theorem mixed_denominator_factor_product_le {D E : Finset ℕ}
    {R : ℚ} {Q L : ℕ} (hCard : D.card = 9) (hQ : Q ∈ D)
    (hLarge : L ^ 128 ≤ Q) (hE : E ⊆ D.erase Q)
    (hPos : ∀ p ∈ D, 0 < p) (hR : 0 ≤ R)
    (hScale : 1022 * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    (∏ p ∈ E, p) ≤ L ^ (2 ^ 8 - 2 ^ (8 - E.card)) := by
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  have hEraseCard : (D.erase Q).card = 8 := by
    rw [Finset.card_erase_of_mem hQ, hCard]
  have hPrefixes (k : ℕ) (hk : k ≤ 8) :
      ∃ U ⊆ D.erase Q, U.card = k ∧ ∀ p ∈ U, p < L ^ (2 ^ (k - 1)) := by
    obtain ⟨U, hUD, hUCard, hSmall, _⟩ :=
      exists_mixed_denominator_prefix_of_scale (k := k) hCard.le (by omega)
        hPos hR hScale hBalance
    have hCut : L ^ (2 ^ (k - 1)) ≤ L ^ 128 :=
      Nat.pow_le_pow_right hL (show (2 : ℕ) ^ (k - 1) ≤ 2 ^ 7 from
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    refine ⟨U, ?_, hUCard, hSmall⟩
    intro p hp
    exact Finset.mem_erase.mpr ⟨fun hpQ =>
      ((hSmall p hp).trans_le hCut).not_ge (hpQ.symm ▸ hLarge), hUD hp⟩
  exact prod_le_of_dense_prefixes hEraseCard hE hPrefixes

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

#print axioms mixed_denominator_factor_product_le
#print axioms mixed_denominator_four_factor_product_le

end OMA.Erdos1052Z11MixedDenominatorFourFactorProduct
