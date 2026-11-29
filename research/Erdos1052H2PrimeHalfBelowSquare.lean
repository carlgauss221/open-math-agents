import Erdos1052H2ExponentCongruence

namespace OMA.Erdos1052H2PrimeHalfBelowSquare

open scoped BigOperators
open OMA.Erdos1052H2ExponentCongruence (prime_index_eq_three_or_ge_2203 prime_index_eq_three_or_ge_2657)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem nine_not_dvd_half {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ¬ 9 ∣ m / 2 := by
  intro h
  obtain ⟨k, hk⟩ := h
  have hpow : 4 ^ 9 + 1 ∣ 2 ^ m + 1 := by
    have ho : Odd (9 * k) := Nat.odd_iff.mpr (by omega)
    have h := Odd.nat_add_dvd_pow_add_pow (4 ^ 9) 1 (Nat.Odd.of_mul_right ho)
    rw [one_pow] at h
    have hm : m = 2 * (9 * k) := by omega
    rw [hm, pow_mul, pow_mul]
    exact h
  have hz : z.Prime := by rcases hZ with rfl | rfl | rfl <;> norm_num
  have hz7 : 7 ≤ z := by rcases hZ with rfl | rfl | rfl <;> decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz hz7 E hm4
  have h37z : 37 ∉ ({z} : Finset ℕ) := by rcases hZ with rfl | rfl | rfl <;> decide
  have h19z : 19 ∉ ({z} : Finset ℕ) := by rcases hZ with rfl | rfl | rfl <;> decide
  have h37 := F2 37 (by norm_num) (by decide) h37z
    ((by decide : 37 ∣ 4 ^ 9 + 1).trans hpow)
  have h19 := F1 19 (by norm_num) (by decide) h19z 37 h37 (by decide)
  exact h5no 19 h19 (by decide)

private theorem exponent_has_one_prime_of_bounds {m cutoff : ℕ}
    (hm4 : m % 4 = 2) (hm : 6 < m) (h9 : ¬ 9 ∣ m / 2)
    (hIndex : ∀ {d : ℕ}, d.Prime → d ∣ m / 2 → d = 3 ∨ cutoff ≤ d) :
    (¬ 3 ∣ m → m < 2 * cutoff ^ 2 → ∃ p, p.Prime ∧ cutoff ≤ p ∧ m = 2 * p) ∧
    (3 ∣ m → m < 6 * cutoff ^ 2 → ∃ p, p.Prime ∧ cutoff ≤ p ∧ m = 6 * p) := by
  have prime_of_small_factor {k : ℕ} (hk : 1 < k) (hdiv : k ∣ m / 2)
      (h3 : ¬ 3 ∣ k) (hlt : k < cutoff ^ 2) : k.Prime ∧ cutoff ≤ k := by
    have hp := Nat.minFac_prime (by omega : k ≠ 1)
    have hd := Nat.minFac_dvd k
    have hmin : cutoff ≤ k.minFac := by
      rcases hIndex hp (hd.trans hdiv) with h | h
      · exact (h3 (h ▸ hd)).elim
      · exact h
    have hk0 : 0 < k := by omega
    refine ⟨?_, hmin.trans (Nat.minFac_le hk0)⟩
    by_contra hc
    exact (not_le_of_gt hlt) ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self hk0 hc))
  constructor
  · intro h3 hu
    have hd3 : ¬ 3 ∣ m / 2 := by
      rintro ⟨j, hj⟩
      exact h3 ⟨2 * j, by omega⟩
    obtain ⟨hp, hlow⟩ := prime_of_small_factor (by omega) (dvd_refl (m / 2)) hd3
      (by omega)
    exact ⟨m / 2, hp, hlow, by omega⟩
  · intro h3 hu
    have hm3 := Nat.mod_eq_zero_of_dvd h3
    have hd3 : 3 ∣ m / 2 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨k, hk⟩ := hd3
    have hk3 : ¬ 3 ∣ k := by
      rintro ⟨j, hj⟩
      exact h9 ⟨j, by omega⟩
    have hkd : k ∣ m / 2 := ⟨3, by rw [hk, Nat.mul_comm]⟩
    obtain ⟨hp, hlow⟩ := prime_of_small_factor (by omega) hkd hk3 (by omega)
    exact ⟨k, hp, hlow, by omega⟩

/-- Below the square of the prime index bound, the part of the half-exponent coprime to 3 is prime. -/
theorem exponent_has_one_large_prime {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 6 < m) :
    (¬ 3 ∣ m → m < 2 * 2203 ^ 2 → ∃ p, p.Prime ∧ 2203 ≤ p ∧ m = 2 * p) ∧
    (3 ∣ m → m < 6 * 2203 ^ 2 → ∃ p, p.Prime ∧ 2203 ≤ p ∧ m = 6 * p) := by
  exact exponent_has_one_prime_of_bounds hm4 hm (nine_not_dvd_half hZ hP E hm4)
    (prime_index_eq_three_or_ge_2203 hZ hP E hm4)

/-- The same prime-index reduction for the valuation of a unitary perfect number. -/
theorem valuation_has_one_large_prime {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    (¬ 3 ∣ padicValNat 2 n → padicValNat 2 n < 2 * 2203 ^ 2 →
      ∃ p, p.Prime ∧ 2203 ≤ p ∧ padicValNat 2 n = 2 * p) ∧
    (3 ∣ padicValNat 2 n → padicValNat 2 n < 6 * 2203 ^ 2 →
      ∃ p, p.Prime ∧ 2203 ≤ p ∧ padicValNat 2 n = 6 * p) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact exponent_has_one_large_prime hZ hP E h4 hm

/-- Below the square of the prime index bound, the part of the half-exponent coprime to 3 is prime. -/
theorem exponent_has_one_large_prime_2657 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 6 < m) :
    (¬ 3 ∣ m → m < 2 * 2657 ^ 2 → ∃ p, p.Prime ∧ 2657 ≤ p ∧ m = 2 * p) ∧
    (3 ∣ m → m < 6 * 2657 ^ 2 → ∃ p, p.Prime ∧ 2657 ≤ p ∧ m = 6 * p) := by
  exact exponent_has_one_prime_of_bounds hm4 hm (nine_not_dvd_half hZ hP E hm4)
    (prime_index_eq_three_or_ge_2657 hZ hP E hm4)

/-- The same prime-index reduction for the valuation of a unitary perfect number. -/
theorem valuation_has_one_large_prime_2657 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    (¬ 3 ∣ padicValNat 2 n → padicValNat 2 n < 2 * 2657 ^ 2 →
      ∃ p, p.Prime ∧ 2657 ≤ p ∧ padicValNat 2 n = 2 * p) ∧
    (3 ∣ padicValNat 2 n → padicValNat 2 n < 6 * 2657 ^ 2 →
      ∃ p, p.Prime ∧ 2657 ≤ p ∧ padicValNat 2 n = 6 * p) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact exponent_has_one_large_prime_2657 hZ hP E h4 hm

end OMA.Erdos1052H2PrimeHalfBelowSquare
