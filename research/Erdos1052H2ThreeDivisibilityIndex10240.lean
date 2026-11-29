import Erdos1052H2ThreeTimesPrimeIndex
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ThreeDivisibilityIndex10240
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open scoped BigOperators
open OMA.Erdos1052H2ThreeTimesPrimeIndex
  (prime_factor_of_sixth_eq_6529_or_ge_10240 valuation_eq_39174_of_three_dvd_lt_61440)
open OMA.Erdos1052H2ValuationPrimeFactors (divisor_is_prime_or_product_of_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144
open private nine_not_dvd_half from Erdos1052H2PrimeHalfBelowSquare

private theorem prime_76471 : (76471 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide)
    [2, 3, 5, 2549] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime_252201359 : (252201359 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 28) (by decide)
    [2, 17, 97, 76471] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | exact prime_76471 | norm_num

private theorem prime_2017610873 : (2017610873 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide)
    [2, 2, 2, 252201359] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | exact prime_252201359 | norm_num

private theorem prime_2273445820180177129 : (2273445820180177129 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 61) (by decide)
    [2, 2, 2, 3, 3, 3, 17, 47, 6529, 2017610873] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_2017610873 | norm_num

/-- A prime factor of the geometric term at index 19587 contradicts the
restriction on simple primes supplying a factor of five. -/
theorem not_dvd_half_19587 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) : ¬ 19587 ∣ m / 2 := by
  intro hd
  have hz : z.Prime := by rcases hZ with rfl | rfl | rfl <;> norm_num
  have hz7 : 7 ≤ z := by rcases hZ with rfl | rfl | rfl <;> decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, F2, _, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz hz7 E h4
  let q := 2273445820180177129
  have hq : q.Prime := prime_2273445820180177129
  have hqZ : q ∉ ({z} : Finset ℕ) := by rcases hZ with rfl | rfl | rfl <;> decide
  have hmod := (squarePower_modEq q 4 15 19587 (by decide)).symm.add_right 1
  have hqd : q ∣ 4 ^ 19587 + 1 :=
    Nat.modEq_zero_iff_dvd.mp (hmod.trans (by decide))
  exact h5no q (F2 q hq (by decide) hqZ (hqd.trans (pow_add_one_dvd_of_dvd_half h4 hd))) (by decide)

/-- Every prime divisor of the sixth of a valuation divisible by three is at least 10240. -/
theorem prime_factor_of_sixth_ge_10240 {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hp : p.Prime) (hpd : p ∣ m / 6) : 10240 ≤ p := by
  rcases prime_factor_of_sixth_eq_6529_or_ge_10240 hZ hP E h4 h3 hp hpd with rfl | h
  · have hm6 : m / 2 = 3 * (m / 6) := by obtain ⟨j, hj⟩ := h3; omega
    exact (not_dvd_half_19587 hZ hP E h4 (hm6 ▸ Nat.mul_dvd_mul_left 3 hpd)).elim
  · exact h

/-- If the valuation exceeds six and is divisible by three, its sixth is
prime whenever it is less than 10240 squared. -/
theorem sixth_prime_below_10240_square {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hm : 6 < m) (hlt : m / 6 < 10240 ^ 2) :
    (m / 6).Prime := by
  have hm6 : m / 2 = 3 * (m / 6) := by obtain ⟨j, hj⟩ := h3; omega
  have hk1 : 1 < m / 6 := by obtain ⟨j, hj⟩ := h3; omega
  have hkD : m / 6 ∣ m / 2 := ⟨3, hm6.trans (Nat.mul_comm 3 (m / 6))⟩
  have hk3 : ¬ 3 ∣ m / 6 := fun hd =>
    nine_not_dvd_half hZ hP E h4 (hm6 ▸ Nat.mul_dvd_mul_left 3 hd)
  rcases divisor_is_prime_or_product_of_two hZ hP E h4 hk1 hkD hk3
      (hlt.trans (by decide)) with hp | ⟨p, q, hp, hq, _, _, heq, _, _⟩
  · exact hp
  have hpLo := prime_factor_of_sixth_ge_10240 hZ hP E h4 h3 hp ⟨q, heq⟩
  have hqLo := prime_factor_of_sixth_ge_10240 hZ hP E h4 h3 hq
    ⟨p, heq.trans (Nat.mul_comm p q)⟩
  have hlo := Nat.mul_le_mul hpLo hqLo
  rw [← heq] at hlo
  exact ((not_le_of_gt hlt) (by simpa only [pow_two] using hlo)).elim

/-- A unitary-perfect integer in these branches has no valuation in the
interval (6, 61440) divisible by three. -/
theorem valuation_ge_61440_of_three_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) : 61440 ≤ padicValNat 2 n := by
  by_contra! hlt
  have hEq := valuation_eq_39174_of_three_dvd_lt_61440 h hZ hS h4 hm h3 hlt
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact not_dvd_half_19587 hZ hP E h4 ⟨1, by omega⟩

end OMA.Erdos1052H2ThreeDivisibilityIndex10240
