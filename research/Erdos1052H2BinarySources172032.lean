import Erdos1052H2BinaryCutoff159744
import Erdos1052H2BinaryDivisorResiduesEight
import Erdos1052H2ThreeDivisibilityIndex28672
import Erdos1052H2SmallDivisorSimpleSource
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2BinarySources172032

open OMA.Erdos1052H2BinaryCutoff122880 (five_and_thirteen_simple_of_three_dvd)
open OMA.Erdos1052H2BinaryCutoff159744 (binary_prime_cutoff_of_three_dvd_lt_159744)
open OMA.Erdos1052H2BinaryDivisorResiduesEight (binary_factors_have_additional_primes_five_mod_eight)
open OMA.Erdos1052H2ThreeDivisibilityIndex28672 (valuation_choices_below_172032_of_three_dvd)
open OMA.Erdos1052H2SmallDivisorSimpleSource (existsUnique_simple_source_of_not_dvd_binary)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private binary_factorization from Erdos1052H2TwoLargeBinaryDivisors

/-- The cutoff persists on the enlarged interval, whose surviving
valuations all lie in the previously checked range. -/
theorem binary_prime_cutoff_of_three_dvd_lt_172032 {n z q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 172032)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ 10207256677 ≤ q := by
  have hcases := valuation_choices_below_172032_of_three_dvd h hZ hS h4 hm h3 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  have hsmall : padicValNat 2 n < 159744 := by omega
  exact binary_prime_cutoff_of_three_dvd_lt_159744 h hZ hS h4 hm h3 hsmall hq hd

/-- In the class five modulo eight, the coefficient of twelve times the
index is odd. -/
theorem odd_coefficient_of_mod_eight {p q : ℕ} (h8 : q % 8 = 5)
    (hPeriod : 12 * p ∣ q - 1) : ∃ j : ℕ, q = 12 * p * (2 * j + 1) + 1 := by
  obtain ⟨j, hj⟩ := hPeriod
  have hOdd : j % 2 = 1 := by
    by_contra! hn
    have hEven : j = 2 * (j / 2) := by omega
    have hMul : 12 * p * j = 8 * (3 * p * (j / 2)) := by
      calc
        _ = 12 * p * (2 * (j / 2)) := congrArg (fun k : ℕ => 12 * p * k) hEven
        _ = _ := by ring
    have hEq := hj.trans hMul
    omega
  refine ⟨j / 2, ?_⟩
  have hEq : j = 2 * (j / 2) + 1 := by omega
  rw [hEq] at hj
  omega

private theorem large_binary_prime_is_simple {n z q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) (hB : 10207256677 ≤ q) :
    q ∣ n ∧ n.factorization q = 1 := by
  have hq2 : q ≠ 2 := by omega
  have hqz : q ≠ z := by rcases hZ with rfl | rfl | rfl <;> omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hqP := F2 q hq hq2 (by simpa using hqz) hd
  have hqN := Finset.mem_of_mem_erase (Finset.mem_filter.mp hqP).1
  exact ⟨Nat.dvd_of_mem_primeFactors hqN, hs q hqN hq2 hqz⟩

/-- In the eight-candidate window, both factors of the binary term supply
a large simple prime congruent to five modulo eight. -/
theorem two_large_simple_divisors_five_mod_eight {n z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 172032) :
    let a : ℕ := 4 ^ (padicValNat 2 n / 6)
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      q ∣ a + 1 ∧ r ∣ a * (a - 1) + 1 ∧
      10207256677 ≤ q ∧ 10207256677 ≤ r ∧ q % 8 = 5 ∧ r % 8 = 5 ∧
      q ∣ n ∧ r ∣ n ∧ n.factorization q = 1 ∧ n.factorization r = 1 := by
  dsimp only
  let p := padicValNat 2 n / 6
  have hmIndex : padicValNat 2 n = 6 * p := by dsimp [p]; omega
  have hcases := valuation_choices_below_172032_of_three_dvd h hZ hS h4 hm h3 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  have hpMin : 4 ≤ p := by dsimp [p]; omega
  have hpList : p = 12979 ∨ p = 13873 ∨ p = 17827 ∨ p = 20051 ∨ p = 20563 ∨ p = 21617 ∨
      p = 25097 ∨ p = 26041 := by dsimp [p]; omega
  have hp : p.Prime := by
    rcases hpList with he | he | he | he | he | he | he | he <;> rw [he] <;> norm_num
  obtain ⟨h65, h25, h169⟩ := five_and_thirteen_simple_of_three_dvd h hZ hS h4 h3
  rw [hmIndex] at h65 h25 h169
  obtain ⟨q, r, hq, hr, hqr, hqd, hrd, hq5, hq13, hr5, hr13, hq8, hr8⟩ :=
    binary_factors_have_additional_primes_five_mod_eight hp hpMin
      ((by decide : 13 ∣ 65).trans h65) h25 h169
  have hEq := binary_factorization p
  dsimp only at hEq
  have hBq : q ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [hmIndex, ← hEq]
    exact hqd.trans (dvd_mul_right _ _)
  have hBr : r ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [hmIndex, ← hEq]
    exact hrd.trans (dvd_mul_left _ _)
  have bound (s : ℕ) (hs : s.Prime) (hd : s ∣ 2 ^ padicValNat 2 n + 1)
      (h5 : s ≠ 5) (h13 : s ≠ 13) : 10207256677 ≤ s := by
    rcases binary_prime_cutoff_of_three_dvd_lt_172032 h hZ hS h4 hm h3 hlt hs hd with h | h | h
    · exact (h5 h).elim
    · exact (h13 h).elim
    · exact h
  have hqB := bound q hq hBq hq5 hq13
  have hrB := bound r hr hBr hr5 hr13
  obtain ⟨hqn, hq1⟩ := large_binary_prime_is_simple h hZ hS hq hBq hqB
  obtain ⟨hrn, hr1⟩ := large_binary_prime_is_simple h hZ hS hr hBr hrB
  exact ⟨q, r, hq, hr, hqr, hqd, hrd, hqB, hrB, hq8, hr8, hqn, hrn, hq1, hr1⟩

/-- The unique simple source conclusion holds throughout the extended window. -/
theorem existsUnique_simple_source_below_binary_cutoff {n z p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 172032)
    (he : 32 ∣ n.factorization z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) (hpn : p ∣ n)
    (hp5 : p ≠ 5) (hp13 : p ≠ 13) (hpLt : p < 10207256677) (hp64 : p % 64 ≠ 1) :
    ∃! q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∣ n ∧ p ∣ q + 1 := by
  apply existsUnique_simple_source_of_not_dvd_binary h hS he hp hp2 hpz hpn hp64
  intro hd
  rcases binary_prime_cutoff_of_three_dvd_lt_172032 h hZ hS h4 hm h3 hlt hp hd with h5 | h13 | hge
  · exact hp5 h5
  · exact hp13 h13
  · omega

end OMA.Erdos1052H2BinarySources172032
