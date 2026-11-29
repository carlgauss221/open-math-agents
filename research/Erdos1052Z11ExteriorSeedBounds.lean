import Erdos1052Z11ExactBalanceValuations
import Erdos1052Z11Without240283
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorSeedBounds

open scoped BigOperators
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)
open private W from Erdos1052Z11Without240283

def seedRatio (m e : ℕ) : ℚ :=
  (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e)

theorem seedRatio_nonneg (m e : ℕ) : 0 ≤ seedRatio m e := by
  unfold seedRatio
  positivity

set_option maxHeartbeats 1000000 in
theorem seedRatio_le {m e m₀ e₀ : ℕ} (hm : m₀ ≤ m) (he : e₀ ≤ e) :
    seedRatio m e ≤ seedRatio m₀ e₀ := by
  unfold seedRatio
  have hm' : (2 : ℚ) ^ m₀ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have he' : (11 : ℚ) ^ e₀ ≤ 11 ^ e := pow_le_pow_right₀ (by norm_num) he
  exact mul_le_mul (add_le_add_right (one_div_le_one_div_of_le (by positivity) hm') _)
    (add_le_add_right (one_div_le_one_div_of_le (by positivity) he') _)
    (by positivity) (by positivity)

theorem abundance_eq_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    seedRatio m e * ∏ p ∈ P, W p = 2 := by
  have hNum : ((2 : ℚ) ^ m + 1) * (1 + (11 : ℚ) ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have hDen : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hRatio : ∏ p ∈ P, W p = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hPos : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    unfold W
    field_simp
  rw [hRatio, seedRatio]
  field_simp
  rw [pow_succ] at hNum
  linear_combination hNum

/-- Core successor divisibility gives simultaneous lower bounds on the two seed exponents. -/
theorem exponents_ge_of_core {m e m₀ e₀ : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : C ⊆ P)
    (hTwo : 2 ^ m₀ ∣ ∏ p ∈ C, (p + 1))
    (hEleven : 11 ^ e₀ ∣ ∏ p ∈ C, (p + 1)) :
    m₀ ≤ m ∧ e₀ ≤ e := by
  obtain ⟨hm, he⟩ := exact_of_balance hP E hm4 he4
  have hProd : (∏ p ∈ P, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hDvd := Finset.prod_dvd_prod_of_subset C P (fun p => p + 1) hC
  exact ⟨hm ▸ (Nat.prime_two.pow_dvd_iff_le_factorization hProd).mp (hTwo.trans hDvd),
    he ▸ ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hProd).mp (hEleven.trans hDvd)⟩

end OMA.Erdos1052Z11ExteriorSeedBounds
