import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Bounds on the repeated odd primes in the non-admissible branch of Erdős 1052.

The admissibility predicate is the one used in H3 of the reduction in pull request 15966.
The order argument generalizes the fixed-modulus mod128 lemma in the project's
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1 reduction.
-/

namespace Erdos1052RepeatedPrimes

open scoped BigOperators

def Admissible (S : Finset ℕ) : Prop :=
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097

private theorem one_sub_sum_le_prod {α : Type*} (S : Finset α) (w : α → ℚ)
    (h0 : ∀ z ∈ S, 0 ≤ w z) (h1 : ∀ z ∈ S, w z ≤ 1) :
    1 - ∑ z ∈ S, w z ≤ ∏ z ∈ S, (1 - w z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hz0 := h0 z (Finset.mem_insert_self _ _)
    have hz1 := h1 z (Finset.mem_insert_self _ _)
    have hT0 : ∀ x ∈ T, 0 ≤ w x := fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hT1 : ∀ x ∈ T, w x ≤ 1 := fun x hx => h1 x (Finset.mem_insert_of_mem hx)
    have hsum : 0 ≤ ∑ x ∈ T, w x := Finset.sum_nonneg hT0
    rw [Finset.sum_insert hz, Finset.prod_insert hz]
    calc
      1 - (w z + ∑ x ∈ T, w x) ≤ (1 - w z) * (1 - ∑ x ∈ T, w x) := by
        nlinarith [mul_nonneg hz0 hsum]
      _ ≤ (1 - w z) * ∏ x ∈ T, (1 - w x) :=
        mul_le_mul_of_nonneg_left (ih hT0 hT1) (sub_nonneg.mpr hz1)

theorem admissible_of_scaled_sum (S : Finset ℕ)
    (hsum : ∑ z ∈ S, ((S.card : ℚ) + 3) / ((z : ℚ) + 1) ≤ 4 / 2101) :
    Admissible S := by
  let c : ℚ := (S.card : ℚ) + 3
  let w (z : ℕ) : ℚ := c / ((z : ℚ) + 1)
  have hc : 3 ≤ c := by
    dsimp [c]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hw0 : ∀ z ∈ S, 0 ≤ w z := by
    intro z _
    dsimp [w]
    exact div_nonneg (by linarith) (by positivity)
  have hwBound {z : ℕ} (hz : z ∈ S) : w z ≤ 4 / 2101 :=
    (Finset.single_le_sum (f := w) hw0 hz).trans hsum
  have hw1 : ∀ z ∈ S, w z ≤ 1 := fun _ hz => (hwBound hz).trans (by norm_num)
  refine ⟨?_, ?_⟩
  · intro z hz
    have h := (div_le_iff₀ (show 0 < (z : ℚ) + 1 by positivity)).mp (hwBound hz)
    have h128 : (128 : ℚ) ≤ (z : ℚ) := by linarith
    have hsize : (S.card : ℚ) + 3 ≤ (z : ℚ) := by linarith
    exact ⟨by exact_mod_cast h128, by exact_mod_cast hsize⟩
  · have hprod := one_sub_sum_le_prod S w hw0 hw1
    change (∑ z ∈ S, w z) ≤ 4 / 2101 at hsum
    have hl : (2097 : ℚ) / 2101 ≤ ∏ z ∈ S, (1 - w z) := by linarith
    calc
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) =
          ∏ z ∈ S, (1 - w z)⁻¹ := by
        apply Finset.prod_congr rfl
        intro z _
        dsimp [w]
        rw [one_sub_div (by positivity : (z : ℚ) + 1 ≠ 0), inv_div]
        congr 1
        dsimp [c]
        ring
      _ = (∏ z ∈ S, (1 - w z))⁻¹ := by simp only [Finset.prod_inv_distrib]
      _ ≤ 2101 / 2097 := by
        have hp : 0 < ∏ z ∈ S, (1 - w z) := (by norm_num : 0 < (2097 : ℚ) / 2101).trans_le hl
        rw [← one_div]
        apply (div_le_iff₀ hp).mpr
        linarith

theorem reciprocal_sum_of_nonadmissible (S : Finset ℕ) (h : ¬ Admissible S) :
    4 / (2101 * ((S.card : ℚ) + 3)) < ∑ z ∈ S, 1 / ((z : ℚ) + 1) := by
  by_contra! hn
  apply h
  apply admissible_of_scaled_sum
  let c : ℚ := (S.card : ℚ) + 3
  have hc : 0 < c := by
    dsimp [c]
    positivity
  change ∑ z ∈ S, c / ((z : ℚ) + 1) ≤ 4 / 2101
  calc
    (∑ z ∈ S, c / ((z : ℚ) + 1)) = c * ∑ z ∈ S, 1 / ((z : ℚ) + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [← mul_div_assoc, mul_one]
    _ ≤ c * (4 / (2101 * c)) := mul_le_mul_of_nonneg_left hn hc.le
    _ = 4 / 2101 := by field_simp [ne_of_gt hc]

theorem small_member_of_nonadmissible (S : Finset ℕ) (h : ¬ Admissible S) :
    ∃ z ∈ S, 4 * (z + 1) < 2101 * S.card * (S.card + 3) := by
  by_contra! hall
  apply h
  by_cases hempty : S.card = 0
  · have hS := Finset.card_eq_zero.mp hempty
    norm_num [Admissible, hS]
  have hqr : 0 < (S.card : ℚ) := by
    exact_mod_cast (Nat.pos_of_ne_zero hempty)
  apply admissible_of_scaled_sum
  calc
    _ ≤ ∑ _z ∈ S, (4 : ℚ) / (2101 * (S.card : ℚ)) := by
      apply Finset.sum_le_sum
      intro z hz
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hzq : 2101 * (S.card : ℚ) * ((S.card : ℚ) + 3) ≤ 4 * ((z : ℚ) + 1) := by
        exact_mod_cast (hall z hz)
      simpa only [mul_comm, mul_left_comm] using hzq
    _ = 4 / 2101 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [ne_of_gt hqr]

private theorem two_pow_eq_neg_one_of_dvd {p a : ℕ} (hd : p ∣ 2 ^ a + 1) :
    (2 : ZMod p) ^ a = -1 := by
  have hz : (2 : ZMod p) ^ a + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  exact eq_neg_of_add_eq_zero_left hz

private theorem two_pow_dvd_card_sub_one {p a t : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (x : ZMod p) (ha : 2 ^ t ∣ a) (hminus : x ^ a = -1) :
    2 ^ (t + 1) ∣ p - 1 := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  have h2Fact : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by norm_num
        _ = -1 + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
  obtain ⟨m, hm⟩ := ha
  let y : ZMod p := x ^ m
  have hy : y ^ (2 ^ t) = -1 := by
    dsimp [y]
    rw [← pow_mul, mul_comm m (2 ^ t), ← hm]
    exact hminus
  have hpow : y ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ (2 : ℕ) t, pow_mul, hy]
    norm_num
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity : (2 : ℕ) ^ (t + 1) ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hord : orderOf y = 2 ^ (t + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := t) (by simpa only [hy] using hne) hpow
  let u : (ZMod p)ˣ := Units.mk0 y hy0
  have hc : Fintype.card (ZMod p)ˣ = p - 1 := by rw [Fintype.card_units, ZMod.card]
  have hu : u ^ (p - 1) = 1 := by
    rw [← hc]
    exact pow_card_eq_one
  have hyp : y ^ (p - 1) = 1 := by
    simpa [u] using congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hu
  exact hord ▸ orderOf_dvd_of_pow_eq_one hyp

/-- If \(2^t\) divides \(a\), every odd prime divisor of \(2^a+1\) is \(1\bmod 2^{t+1}\). -/
theorem two_pow_dvd_prime_sub_one {p a t : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : 2 ^ t ∣ a) (hd : p ∣ 2 ^ a + 1) : 2 ^ (t + 1) ∣ p - 1 :=
  two_pow_dvd_card_sub_one hp hp2 2 ha (two_pow_eq_neg_one_of_dvd hd)

/-- For \(t\ge2\), the congruence gains another factor of two. -/
theorem two_pow_succ_dvd_prime_sub_one {p a t : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ht : 2 ≤ t) (ha : 2 ^ t ∣ a) (hd : p ∣ 2 ^ a + 1) :
    2 ^ (t + 2) ∣ p - 1 := by
  have h4 : 4 ∣ a := (pow_dvd_pow (2 : ℕ) ht).trans ha
  obtain ⟨m, hm⟩ := h4
  have hminus := two_pow_eq_neg_one_of_dvd hd
  let u : ZMod p := (2 : ZMod p) ^ m
  have hu : u ^ 4 = -1 := by
    dsimp [u]
    rw [← pow_mul, mul_comm m 4, ← hm]
    exact hminus
  let x : ZMod p := u - u ^ 3
  have hsq : x ^ 2 = 2 := by
    have h6 : u ^ 6 = u ^ 2 * u ^ 4 := pow_add u 2 4
    calc
      x ^ 2 = u ^ 2 - 2 * u ^ 4 + u ^ 6 := by
        dsimp [x]
        ring
      _ = 2 := by rw [h6, hu]; ring
  have hx : x ^ (2 * a) = -1 := by rw [pow_mul, hsq, hminus]
  have ha' : 2 ^ (t + 1) ∣ 2 * a := by
    rw [pow_succ, mul_comm 2 a]
    exact Nat.mul_dvd_mul_right ha 2
  exact two_pow_dvd_card_sub_one (t := t + 1) hp hp2 x ha' hx

theorem small_repeated_prime_has_other_source (S P : Finset ℕ) (e : ℕ → ℕ) {a t : ℕ}
    (hS : ∀ z ∈ S, z.Prime ∧ z ≠ 2) (hbad : ¬ Admissible S) (ht : 2 ≤ t) (ha : 2 ^ t ∣ a)
    (hlarge : 2101 * S.card * (S.card + 3) ≤ 4 * (2 ^ (t + 2) + 2))
    (hsources : ∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ P, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ e q) :
    ∃ z ∈ S, 4 * (z + 1) < 2101 * S.card * (S.card + 3) ∧ ¬ z ∣ 2 ^ a + 1 ∧
      ∃ q ∈ P, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ e q := by
  obtain ⟨z, hz, hzsmall⟩ := small_member_of_nonadmissible S hbad
  obtain ⟨hzprime, hzne⟩ := hS z hz
  have hz2 : 2 < z := lt_of_le_of_ne hzprime.two_le hzne.symm
  have hn : ¬ z ∣ 2 ^ a + 1 := by
    intro hd
    have horders := two_pow_succ_dvd_prime_sub_one hzprime hz2 ht ha hd
    have hbound := Nat.le_of_dvd (by omega : 0 < z - 1) horders
    omega
  refine ⟨z, hz, hzsmall, hn, ?_⟩
  apply (hsources z hz).resolve_left
  intro hd
  have hsq : z ∣ z ^ 2 := by rw [pow_two]; exact dvd_mul_right z z
  exact hn (dvd_trans hsq hd)

end Erdos1052RepeatedPrimes
