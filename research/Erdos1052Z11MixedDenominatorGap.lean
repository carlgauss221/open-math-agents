import Erdos1052Z11LargeTailAbundanceGap
import Erdos1052Z11Core45ReducedDenominator
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11MixedDenominatorGap

open scoped BigOperators
open private W weight_one from Erdos1052Z11Without240283
open private tail_weights_le_pow weight_pow_le_linear no_two_of_small_rational_correction
  from Erdos1052Z11LargeTailAbundanceGap
open private den_weight_product_dvd from Erdos1052Z11Core45ReducedDenominator

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 125000

/-- A bounded number of tail factors contributes at most `2^d - 1`
to the rational gap coefficient. -/
theorem mixed_denominator_correction_has_small_of_card {D : Finset ℕ} {R : ℚ} {L d : ℕ}
    (hNonempty : D.Nonempty) (hDCard : D.card ≤ d) (hPos : ∀ p ∈ D, 0 < p)
    (hR : 0 ≤ R) (hScale : 2 * (2 ^ d - 1) * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    ∃ p ∈ D, p < L := by
  by_contra! hFloor
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  obtain ⟨q, hq⟩ := hNonempty
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hPos q hq
  have hqW : 1 < W q := lt_add_of_pos_right 1 (one_div_pos.mpr hqQ)
  have hOne : 1 < ∏ p ∈ D, W p := by
    rw [← Finset.mul_prod_erase D W hq]
    exact hqW.trans_le (le_mul_of_one_le_right (zero_le_one.trans hqW.le)
      (Finset.one_le_prod fun p _ => weight_one p))
  have hCoeff : (((2 : ℕ) ^ d - 1 : ℕ) : ℚ) = (2 : ℚ) ^ d - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow d 2 Nat.zero_lt_two)]
    push_cast
    rfl
  have hUpper : (∏ p ∈ D, W p) ≤ 1 + (((2 : ℕ) ^ d - 1 : ℕ) : ℚ) / L := by
    refine (tail_weights_le_pow hL hDCard hFloor).trans ?_
    simpa only [hCoeff] using weight_pow_le_linear hL d
  have hCast : (R.num.toNat : ℚ) = (R.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ))
      (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hR))
  have hRatio : R = (R.num.toNat : ℚ) / R.den := by
    rw [hCast]
    exact (Rat.num_div_den R).symm
  have hObstruct := no_two_of_small_rational_correction (A := R.num.toNat) (B := R.den)
    (c := 2 ^ d - 1) R.den_pos hOne hUpper hScale
  apply hObstruct
  rwa [← hRatio, mul_comm]

/-- A positive tail with at most nine weights must contain a denominator below
any floor above 1022 times the reduced prefix denominator. -/
theorem mixed_denominator_correction_has_small {D : Finset ℕ} {R : ℚ} {L : ℕ}
    (hNonempty : D.Nonempty) (hDCard : D.card ≤ 9) (hPos : ∀ p ∈ D, 0 < p)
    (hR : 0 ≤ R) (hScale : 1022 * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    ∃ p ∈ D, p < L := by
  exact mixed_denominator_correction_has_small_of_card (d := 9)
    hNonempty hDCard hPos hR hScale hBalance

/-- The added weights multiply the reduced denominator by at most the
product of their denominators. -/
theorem mixed_denominator_prefix_den_le {U : Finset ℕ} {R : ℚ}
    (hPos : ∀ p ∈ U, 0 < p) :
    (R * (∏ p ∈ U, W p)).den ≤ R.den * (∏ p ∈ U, p) := calc
  _ ≤ R.den * (∏ p ∈ U, W p).den :=
    Nat.le_of_dvd (Nat.mul_pos R.den_pos (Rat.den_pos _)) (Rat.mul_den_dvd _ _)
  _ ≤ _ := Nat.mul_le_mul_left _
    (Nat.le_of_dvd (Finset.prod_pos hPos) (den_weight_product_dvd hPos))

/-- The ranked prefix construction works with any fixed tail cardinality bound. -/
theorem exists_mixed_denominator_prefix_of_scale_of_card {D : Finset ℕ} {R : ℚ} {d k L : ℕ}
    (hDCard : D.card ≤ d) (hK : k ≤ D.card) (hPos : ∀ p ∈ D, 0 < p)
    (hR : 0 ≤ R) (hScale : 2 * (2 ^ d - 1) * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    ∃ U ⊆ D, U.card = k ∧ (∀ p ∈ U, p < L ^ (2 ^ (k - 1))) ∧
      (∏ p ∈ U, p) ≤ L ^ (2 ^ k - 1) := by
  let C : ℕ := 2 * (2 ^ d - 1)
  change C * R.den < L at hScale
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨U, hUD, hUCard, hUSmall, hUProd⟩ := ih (by omega)
    let R' := R * ∏ p ∈ U, W p
    let nextFloor := L ^ (2 ^ k)
    have hRemCard := Finset.card_sdiff_add_card_eq_card hUD
    have hRem : (D \ U).Nonempty := Finset.card_pos.mp (by omega)
    have hRemHi : (D \ U).card ≤ d := by omega
    have hPosR' : 0 ≤ R' := mul_nonneg hR
      (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p))
    have hDen' := mixed_denominator_prefix_den_le (R := R) (fun p hp => hPos p (hUD hp))
    have hTwo : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
    have hNextScale : C * R'.den < nextFloor := calc
      _ ≤ C * (R.den * (∏ p ∈ U, p)) := Nat.mul_le_mul_left _ hDen'
      _ ≤ C * (R.den * L ^ (2 ^ k - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUProd)
      _ = (C * R.den) * L ^ (2 ^ k - 1) := (mul_assoc _ _ _).symm
      _ < L * L ^ (2 ^ k - 1) := Nat.mul_lt_mul_of_pos_right hScale (pow_pos hL _)
      _ = nextFloor := by
        rw [← pow_succ']
        congr 1
        omega
    have hBal' : R' * (∏ p ∈ D \ U, W p) = 2 := calc
      _ = R * ((∏ p ∈ D \ U, W p) * ∏ p ∈ U, W p) := by dsimp only [R']; ring
      _ = 2 := by rw [Finset.prod_sdiff hUD, hBalance]
    obtain ⟨x, hx, hxL⟩ := mixed_denominator_correction_has_small_of_card hRem hRemHi
      (fun p hp => hPos p (Finset.mem_sdiff.mp hp).1) hPosR' hNextScale hBal'
    obtain ⟨hxD, hxU⟩ := Finset.mem_sdiff.mp hx
    refine ⟨insert x U, Finset.insert_subset hxD hUD, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxU, hUCard]
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpU
      · exact hxL
      · exact (hUSmall p hpU).trans_le
          (Nat.pow_le_pow_right hL (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    · rw [Finset.prod_insert hxU]
      calc
        _ ≤ L ^ (2 ^ k) * L ^ (2 ^ k - 1) := Nat.mul_le_mul hxL.le hUProd
        _ = _ := by
          rw [← pow_add, pow_succ 2 k]
          congr 1
          omega

/-- Starting above the rational gap scale, successively absorb the small denominators. -/
theorem exists_mixed_denominator_prefix_of_scale {D : Finset ℕ} {R : ℚ} {k L : ℕ}
    (hDCard : D.card ≤ 9) (hK : k ≤ D.card) (hPos : ∀ p ∈ D, 0 < p)
    (hR : 0 ≤ R) (hScale : 1022 * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    ∃ U ⊆ D, U.card = k ∧ (∀ p ∈ U, p < L ^ (2 ^ (k - 1))) ∧
      (∏ p ∈ U, p) ≤ L ^ (2 ^ k - 1) := by
  exact exists_mixed_denominator_prefix_of_scale_of_card (d := 9)
    hDCard hK hPos hR hScale hBalance

/-- The nine mixed denominators all lie below the initial floor raised to `2^8`. -/
theorem mixed_denominator_all_bounded_of_scale {D : Finset ℕ} {R : ℚ} {L : ℕ}
    (hCard : D.card = 9) (hPos : ∀ p ∈ D, 0 < p) (hR : 0 ≤ R)
    (hScale : 1022 * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    ∀ p ∈ D, p < L ^ (2 ^ 8) := by
  obtain ⟨U, hUD, hUCard, hSmall, _⟩ :=
    exists_mixed_denominator_prefix_of_scale (k := 9) hCard.le hCard.ge hPos hR hScale hBalance
  have hEq : U = D := Finset.eq_of_subset_of_card_le hUD (hCard.trans_le hUCard.ge)
  intro p hp
  exact hSmall p (hEq ▸ hp)

/-- Successively absorb the small denominators given by the rational gap for
the far-profile prefix denominator bound. -/
theorem exists_mixed_denominator_prefix {D : Finset ℕ} {R : ℚ} {k : ℕ}
    (hDCard : D.card ≤ 9) (hK : k ≤ D.card) (hPos : ∀ p ∈ D, 0 < p)
    (hR : 0 ≤ R) (hDen : R.den ≤ 10 ^ 478) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    ∃ U ⊆ D, U.card = k ∧ (∀ p ∈ U, p < 10 ^ (482 * 2 ^ (k - 1))) ∧
      (∏ p ∈ U, p) ≤ 10 ^ (482 * (2 ^ k - 1)) := by
  have hScale : 1022 * R.den < (10 : ℕ) ^ 482 :=
    (Nat.mul_le_mul_left 1022 hDen).trans_lt (by decide +kernel)
  simpa only [← pow_mul] using
    exists_mixed_denominator_prefix_of_scale hDCard hK hPos hR hScale hBalance

/-- Nine denominators with the far-profile prefix bound all lie below `10^123392`. -/
theorem mixed_denominator_all_bounded {D : Finset ℕ} {R : ℚ}
    (hCard : D.card = 9) (hPos : ∀ p ∈ D, 0 < p) (hR : 0 ≤ R)
    (hDen : R.den ≤ 10 ^ 478) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    ∀ p ∈ D, p < 10 ^ 123392 := by
  have hScale : 1022 * R.den < (10 : ℕ) ^ 482 :=
    (Nat.mul_le_mul_left 1022 hDen).trans_lt (by decide +kernel)
  simpa only [← pow_mul, show 482 * 2 ^ 8 = 123392 by decide] using
    mixed_denominator_all_bounded_of_scale hCard hPos hR hScale hBalance

#print axioms mixed_denominator_correction_has_small_of_card
#print axioms exists_mixed_denominator_prefix_of_scale_of_card
#print axioms mixed_denominator_correction_has_small
#print axioms mixed_denominator_prefix_den_le
#print axioms exists_mixed_denominator_prefix_of_scale
#print axioms mixed_denominator_all_bounded_of_scale
#print axioms exists_mixed_denominator_prefix
#print axioms mixed_denominator_all_bounded

end OMA.Erdos1052Z11MixedDenominatorGap
