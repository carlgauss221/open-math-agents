import Erdos1052Z11DivisorsAfter2179742219647188991
import Mathlib.Algebra.Order.Ring.Pow

namespace OMA.Erdos1052Z11PureSuccessorTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound geom_bound B_nonneg)

/-- An upper bound for the losses in the product of the pure successor fibers. -/
def tailDelta (L J : ℕ) : ℚ := 8 * (J : ℚ) / ((L : ℚ) + 1) + 44 / (5 * (11 : ℚ) ^ J)

private abbrev weight (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem double_of_power_forms {p q k l j : ℕ}
    (hp : p + 1 = 2 ^ k * 11 ^ j) (hq : q + 1 = 2 ^ l * 11 ^ j) (hle : p < q) :
    2 * p + 1 ≤ q := by
  have hkl : k < l := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (11 ^ j) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h)
    rw [← hp, ← hq] at hh
    omega
  have hh := Nat.mul_le_mul_right (11 ^ j)
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt hkl))
  have hh' : 2 * (p + 1) ≤ q + 1 := calc
    2 * (p + 1) = 2 ^ (k + 1) * 11 ^ j := by rw [hp, pow_succ]; ac_rfl
    _ ≤ q + 1 := hq ▸ hh
  omega

/-- Bound the total weight of successors supported only by `2` and `11`.
The first `J` fibers use the common lower cutoff. The remaining fibers
use the geometric bound for the powers of `11`. -/
theorem pure_successor_prod_le {R : Finset ℕ} {L J : ℕ}
    (hL : 3 ≤ L) (hR : ∀ p ∈ R, L ≤ p)
    (hshape : ∀ p ∈ R, ∃ k j : ℕ, p + 1 = 2 ^ k * 11 ^ j)
    (hδ : tailDelta L J < 1) :
    (∏ p ∈ R, ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ 1 / (1 - tailDelta L J) := by
  classical
  have hJ : 1 ≤ J := by
    by_contra! h
    have h0 : J = 0 := by omega
    subst J
    norm_num [tailDelta] at hδ
  have h4 : 4 ≤ L := by
    by_contra! h
    have h3 : L = 3 := by omega
    subst L
    have hj : (1 : ℚ) ≤ J := by exact_mod_cast hJ
    have ht : (0 : ℚ) ≤ 44 / (5 * (11 : ℚ) ^ J) := by positivity
    norm_num [tailDelta] at hδ
    linarith
  let A : ℚ := 4 / ((L : ℚ) + 1)
  let B : ℚ := 5 / (11 : ℚ) ^ J
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hLq : (4 : ℚ) ≤ L := by exact_mod_cast h4
  have hA1 : A < 1 := by
    dsimp [A]
    rw [div_lt_one (by positivity)]
    linarith
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hJ11 : (11 : ℚ) ≤ (11 : ℚ) ^ J := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 11) hJ
  have hB1 : B < 1 := by
    dsimp [B]
    rw [div_lt_one (by positivity)]
    linarith
  choose! k j hform using hshape
  let S := R.image j
  let Slo := S.filter (fun a => a < J)
  let Shi := S.filter (fun a => ¬ a < J)
  let row (a : ℕ) := R.filter (fun p => j p = a)
  let w (a : ℕ) := ∏ p ∈ row a, weight p
  have hrow {a p : ℕ} (hp : p ∈ row a) : p + 1 = 2 ^ k p * 11 ^ a := by
    obtain ⟨hpR, hpa⟩ := Finset.mem_filter.mp hp
    simpa only [hpa] using hform p hpR
  have hdouble (a : ℕ) (p : ℕ) (hp : p ∈ row a) (q : ℕ) (hq : q ∈ row a) (hpq : p < q) :
      2 * p + 1 ≤ q := double_of_power_forms (hrow hp) (hrow hq) hpq
  have hw0 (a : ℕ) : 0 ≤ w a := by
    apply Finset.prod_nonneg
    intro p hp
    have hpLo := hR p (Finset.mem_filter.mp hp).1
    exact B_nonneg (show 1 ≤ p by omega)
  have hprod : (∏ p ∈ R, weight p) = (∏ a ∈ Slo, w a) * ∏ a ∈ Shi, w a := by
    rw [show (∏ a ∈ Slo, w a) * ∏ a ∈ Shi, w a = ∏ a ∈ S, w a from
      Finset.prod_filter_mul_prod_filter_not S (fun a => a < J) w]
    exact (Finset.prod_fiberwise_of_maps_to
      (fun p hp => Finset.mem_image_of_mem j hp) weight).symm
  have hwlo (a : ℕ) : w a ≤ 1 / (1 - A) := by
    have ht := tail_bound (row a).card (row a) L rfl h4
      (fun p hp => hR p (Finset.mem_filter.mp hp).1) (hdouble a)
    calc
      _ ≤ ((L : ℚ) + 1) / ((L : ℚ) - 3) := ht
      _ = _ := by
        rw [show 1 - A = ((L : ℚ) - 3) / ((L : ℚ) + 1) by
          dsimp [A]
          field_simp
          ring, one_div_div]
  have hlo : (∏ a ∈ Slo, w a) ≤ (1 / (1 - A)) ^ J := by
    have hsub : Slo ⊆ Finset.range J := fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    have hcard : Slo.card ≤ J := by simpa using Finset.card_le_card hsub
    have hbase : (1 : ℚ) ≤ 1 / (1 - A) := (le_div_iff₀ (by linarith)).2 (by linarith)
    calc
      _ ≤ ∏ _a ∈ Slo, 1 / (1 - A) := Finset.prod_le_prod (fun a _ => hw0 a) (fun a _ => hwlo a)
      _ = (1 / (1 - A)) ^ Slo.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ hbase hcard
  have hShi (a : ℕ) (ha : a ∈ Shi) : J ≤ a := Nat.le_of_not_gt (Finset.mem_filter.mp ha).2
  have hwhi (a : ℕ) (ha : a ∈ Shi) : w a ≤ (11 : ℚ) ^ a / ((11 : ℚ) ^ a - 4) := by
    have h11 : 11 ≤ 11 ^ a := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (hJ.trans (hShi a ha))
    have hlow (p : ℕ) (hp : p ∈ row a) : 11 ^ a - 1 ≤ p := by
      have h := Nat.le_mul_of_pos_left (11 ^ a) (show 0 < 2 ^ k p by positivity)
      rw [← hrow hp] at h
      omega
    have ht := tail_bound (row a).card (row a) (11 ^ a - 1) rfl (by omega) hlow (hdouble a)
    refine ht.trans (le_of_eq ?_)
    push_cast [Nat.cast_sub (show 1 ≤ 11 ^ a by omega)]
    ring_nf
  have hhi : (∏ a ∈ Shi, w a) ≤ 1 / (1 - B) := by
    have hstart : 6 ≤ 1 * 11 ^ J := by
      have h : 11 ≤ 11 ^ J := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hJ
      omega
    have hg := geom_bound (z := 11) (c := 4) (v := 1) (by decide)
      Shi.card Shi J rfl hstart hShi
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, show (4 : ℚ) + 1 = 5 by norm_num] at hg
    calc
      _ ≤ ∏ a ∈ Shi, (11 : ℚ) ^ a / ((11 : ℚ) ^ a - 4) := Finset.prod_le_prod (fun a _ => hw0 a) hwhi
      _ ≤ (11 : ℚ) ^ J / ((11 : ℚ) ^ J - 5) := hg
      _ = _ := by
        rw [show 1 - B = ((11 : ℚ) ^ J - 5) / (11 : ℚ) ^ J by
          dsimp [B]
          field_simp, one_div_div]
  have hDelta : (J : ℚ) * A + B ≤ tailDelta L J := by
    dsimp [A, B, tailDelta]
    apply add_le_add
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℚ) J]) (by positivity)
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      linarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 11) J]
  have hBern : 1 - (J : ℚ) * A ≤ (1 - A) ^ J := by
    simpa only [sub_eq_add_neg, mul_neg] using
      (one_add_mul_le_pow (a := -A) (by linarith : (-2 : ℚ) ≤ -A) J)
  have hLoss : 1 - tailDelta L J ≤ (1 - A) ^ J * (1 - B) := by
    calc
      _ ≤ 1 - (J : ℚ) * A - B := by linarith
      _ ≤ (1 - (J : ℚ) * A) * (1 - B) := by
        nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℚ) J) hA0) hB0]
      _ ≤ _ := mul_le_mul_of_nonneg_right hBern (by linarith)
  rw [hprod]
  have hHigh0 : (0 : ℚ) ≤ ∏ a ∈ Shi, w a := Finset.prod_nonneg (fun a _ => hw0 a)
  have hLow0 : (0 : ℚ) ≤ (1 / (1 - A)) ^ J := pow_nonneg (div_nonneg (by norm_num) (by linarith)) _
  calc
    _ ≤ (1 / (1 - A)) ^ J * (1 / (1 - B)) := mul_le_mul hlo hhi hHigh0 hLow0
    _ = 1 / ((1 - A) ^ J * (1 - B)) := by rw [div_pow, one_pow, div_mul_div_comm, one_mul]
    _ ≤ _ := one_div_le_one_div_of_le (by linarith) hLoss

end OMA.Erdos1052Z11PureSuccessorTail
