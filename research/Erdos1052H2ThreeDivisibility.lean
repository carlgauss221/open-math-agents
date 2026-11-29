import Erdos1052H2Z23Suppliers
import Erdos1052H2Z41Branch1303

/-!
# Excluding a factor of 3 in the two-exponent for z = 23 and z = 41

The large-balance estimates exclude exponents greater than 21 when `3 ∣ m`.
The congruence `m % 4 = 2` leaves 6 and 18. At 6 the forced primes already
require at least eight factors of 2 on the left of the balance. At 18 the
factor `2 ^ m + 1` supplies 109, whose successor supplies a second 5.
-/

namespace OMA.Erdos1052H2ThreeDivisibility

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem prime_support {z e : ℕ} (hz : z.Prime) :
    ∀ q : ℕ, q.Prime → q ∣ z ^ e → q ∈ ({z} : Finset ℕ) :=
  fun _ hq hd => Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))

/-- At exponent 6, the simple primes 3, 5, 7, 13 already use too many twos. -/
theorem no_exponent_six {z e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz13 : 13 < z)
    (E : (2 ^ 6 + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (6 + 1) * z ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by omega) E (by decide)
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP (prime_support hz) E
  have h13 := F2 13 (by decide) (by decide) (Finset.notMem_singleton.mpr (by omega)) (by decide)
  have h7 := F1 7 (by decide) (by decide) (Finset.notMem_singleton.mpr (by omega)) 13 h13 (by decide)
  let S : Finset ℕ := {3, 5, 7, 13}
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hSprod : 2 ^ 7 ∣ ∏ p ∈ S, (p + 1) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  have hProd := hSprod.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
  have hzodd : Odd z := Nat.odd_iff.mpr (hz.eq_two_or_odd.resolve_left (by omega))
  have hOdd : z ^ e % 2 = 1 := Nat.odd_iff.mp hzodd.pow
  have hEven : 2 ∣ 1 + z ^ e := Nat.dvd_of_mod_eq_zero (by omega)
  have hNoTwo : ¬ 2 ∣ z ^ e := by
    intro hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    omega
  have hdiv := mul_dvd_mul hEven hProd
  have hleft : 2 ^ 7 * 2 ∣ (2 ^ 6 + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [mul_assoc, mul_comm (2 ^ 7) 2]
    exact hdiv.mul_left (2 ^ 6 + 1)
  rw [E, mul_assoc] at hleft
  have hTwo := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2 ^ 7) hleft
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hTwo with hzEven | hOddProduct
  · exact hNoTwo hzEven
  · obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hOddProduct
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2p).symm

/-- At exponent 18, the prime 109 would supply a second factor of 5. -/
theorem no_exponent_eighteen {z e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz13 : 13 < z) (hz109 : z ≠ 109)
    (E : (2 ^ 18 + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (18 + 1) * z ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨_, _, hNoFive, _⟩ := setup5 hP hz (by omega) E (by decide)
  obtain ⟨_, F2, _, _, _, _, _, _⟩ := facts hP (prime_support hz) E
  exact hNoFive 109 (F2 109 (by norm_num) (by decide)
    (Finset.notMem_singleton.mpr hz109.symm) (by decide)) (by decide)

private theorem no_small_three_multiple {z m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz13 : 13 < z) (hz109 : z ≠ 109)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hsmall : m ≤ 21) (hthree : 3 ∣ m) : False := by
  have hcases : m = 6 ∨ m = 18 := by clear * - h4 hsmall hthree; omega
  rcases hcases with rfl | rfl
  · exact no_exponent_six hP hz hz13 E
  · exact no_exponent_eighteen hP hz hz13 hz109 E

/-- The case z = 23 excludes a factor of 3 in the two-exponent. -/
theorem three_not_dvd_z23 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    ¬ 3 ∣ padicValNat 2 n := by
  intro hthree
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩)
    (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hsmall : padicValNat 2 n ≤ 21 := by
    by_contra! hlarge
    have h103 := (OMA.Erdos1052Z23.h2_z23_large_requires_103 h hS he h4 hlarge).1
    have hp : 103 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
        Nat.mem_primeFactors.mpr ⟨by norm_num, h103, h.2.ne'⟩⟩, by decide⟩
    exact (OMA.Erdos1052Z23Suppliers.three_not_dvd_half_of_103 hP E h4 hp) (by omega)
  exact no_small_three_multiple hP hz (by decide) (by decide) E h4 hsmall hthree

/-- The case z = 41 excludes a factor of 3 in the two-exponent. -/
theorem three_not_dvd_z41 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    ¬ 3 ∣ padicValNat 2 n := by
  intro hthree
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩)
    (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hsmall : padicValNat 2 n ≤ 21 := by
    by_contra! hlarge
    have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 hlarge
    obtain ⟨hd127, hn103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 hlarge
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
    have hzP : 41 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 41)
    have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41) (hd : p ∣ n) : p ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
        Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩, Finset.notMem_singleton.mpr hp41⟩
    have hn103P : 103 ∉ P := fun hp =>
      hn103 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1))
    have he2 : 2 ≤ n.factorization 41 :=
      (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
    have he32 : 32 ≤ n.factorization 41 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero he)
    exact (OMA.Erdos1052Z41Source13.exponent_mod_twelve hP hzP E h4 (by omega) he32
      (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
      (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163) hn103P) (by omega)
  exact no_small_three_multiple hP hz (by decide) (by decide) E h4 hsmall hthree

end OMA.Erdos1052H2ThreeDivisibility
