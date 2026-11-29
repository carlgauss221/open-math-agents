import Erdos1052Z11ExcludeOnly524287
import Erdos1052Z11Without240283
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11MersenneTailAfterThirtyOne

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (fiber_bound)
open private B from Erdos1052Z11Without240283
open private smallMersenne mersenne_exp_ge_17 from Erdos1052Z11At166237Bounds
open private split_product from Erdos1052Z11FineLeaves

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- The contribution of exponent 31 and the tail after the next three composite exponents. -/
def tailBound : ℚ := (2147483648 / 2147483646) * (17179869184 / 17179869182)

/-- The Mersenne bound after separating exponent 31 and discarding exponents 32, 33 and 34. -/
theorem leaf_product (β : ℕ → ℚ) {L : Finset ℕ}
    (hLp : ∀ p ∈ L, p.Prime) (hform : ∀ p ∈ L, ∃ k, p + 1 = 2 ^ k)
    (hβ : ∀ p ∈ L, 1 ≤ β p ∧ β p ≤ B p)
    (hβ1 : ∀ p : ℕ, 2 ≤ p → 1 ≤ β p)
    (hβ31 : β 2147483647 ≤ B 2147483647) :
    ∏ p ∈ L, β p ≤
      (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) * tailBound := by
  classical
  let D₀ := insert 524287 (insert 131071 smallMersenne)
  let D := insert 2147483647 D₀
  have hD (p : ℕ) (hp : p ∈ D) : 1 ≤ β p :=
    hβ1 p ((show ∀ p ∈ D, 2 ≤ p by decide) p hp)
  have htail : ∏ p ∈ L.filter (fun p => p ∉ D), B p ≤ (17179869184 : ℚ) / 17179869182 := by
    have h := fiber_bound (u := 17179869184) (by decide) (L.filter (fun p => p ∉ D)) (fun p hp => by
      obtain ⟨hpL, hpD⟩ := Finset.mem_filter.mp hp
      obtain ⟨k, hk⟩ := hform p hpL
      have h17 := mersenne_exp_ge_17 (hLp p hpL) hk (fun h =>
        hpD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))
      have h35 : 35 ≤ k := by
        by_contra! hlt
        have hpr : (2 ^ k - 1).Prime := by
          simpa only [← hk, Nat.add_sub_cancel] using hLp p hpL
        interval_cases k
        · have eq : p = 131071 := by norm_num at hk; omega
          exact hpD (eq ▸ (by decide : 131071 ∈ D))
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2 ^ 18 - 1) (by decide) (by decide) hpr
        · have eq : p = 524287 := by norm_num at hk; omega
          exact hpD (eq ▸ (by decide : 524287 ∈ D))
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2 ^ 20 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 2 ^ 21 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2 ^ 22 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 2 ^ 23 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2 ^ 24 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 2 ^ 25 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2 ^ 26 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 2 ^ 27 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2 ^ 28 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 233 ∣ 2 ^ 29 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2 ^ 30 - 1) (by decide) (by decide) hpr
        · have eq : p = 2147483647 := by norm_num at hk; omega
          exact hpD (eq ▸ (by decide : 2147483647 ∈ D))
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2 ^ 32 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 2 ^ 33 - 1) (by decide) (by decide) hpr
        · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2 ^ 34 - 1) (by decide) (by decide) hpr
      refine ⟨k - 34, by omega, ?_⟩
      rw [show 17179869184 = 2 ^ 34 by decide, ← pow_add, show k - 34 + 34 = k by omega]
      exact hk)
    simpa [B, show (17179869184 : ℚ) - 2 = 17179869182 by norm_num] using h
  have h := (split_product β (T := L) (D := D) hβ hD).trans
    (mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp)))
  have hPos : 0 ≤ ∏ p ∈ D₀, β p :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p (Finset.mem_insert_of_mem hp))
  have hDsplit : (∏ p ∈ D, β p) = β 2147483647 * ∏ p ∈ D₀, β p := by
    unfold D
    rw [Finset.prod_insert (by decide : 2147483647 ∉ D₀)]
  rw [hDsplit] at h
  have hB := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hβ31 hPos)
    (by positivity : (0 : ℚ) ≤ 17179869184 / 17179869182)
  have hD₀ : (∏ p ∈ D₀, β p) =
      β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287 := by
    unfold D₀ smallMersenne
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  refine h.trans (hB.trans ?_)
  rw [hD₀, tailBound, show B 2147483647 = (2147483648 : ℚ) / 2147483646 by decide +kernel]
  exact le_of_eq (by ring)

end OMA.Erdos1052Z11MersenneTailAfterThirtyOne
