import Erdos1052H2BinaryCutoff196608
import Erdos1052H2BinarySources184320
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2BinarySources196608

open OMA.Erdos1052H2BinaryCutoff122880 (five_and_thirteen_simple_of_three_dvd)
open OMA.Erdos1052H2BinaryCutoff196608 (binary_prime_cutoff_of_three_dvd_lt_196608)
open OMA.Erdos1052H2BinaryDivisorResiduesEight (binary_factors_have_additional_primes_five_mod_eight)
open OMA.Erdos1052H2ThreeDivisibilityIndex32768 (valuation_choices_below_196608_of_three_dvd)
open OMA.Erdos1052H2SmallDivisorSimpleSource (existsUnique_simple_source_of_not_dvd_binary)
open private binary_factorization from Erdos1052H2TwoLargeBinaryDivisors
open private large_binary_prime_is_simple from Erdos1052H2BinarySources172032

/-- In the fourteen-candidate window, both factors of the binary term supply
a large simple prime congruent to five modulo eight. -/
theorem two_large_simple_divisors_five_mod_eight {n z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 196608) :
    let a : ℕ := 4 ^ (padicValNat 2 n / 6)
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      q ∣ a + 1 ∧ r ∣ a * (a - 1) + 1 ∧
      10207256677 ≤ q ∧ 10207256677 ≤ r ∧ q % 8 = 5 ∧ r % 8 = 5 ∧
      q ∣ n ∧ r ∣ n ∧ n.factorization q = 1 ∧ n.factorization r = 1 := by
  dsimp only
  let p := padicValNat 2 n / 6
  have hmIndex : padicValNat 2 n = 6 * p := by dsimp [p]; omega
  have hcases := valuation_choices_below_196608_of_three_dvd h hZ hS h4 hm h3 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  have hpMin : 4 ≤ p := by dsimp [p]; omega
  have hpList : p = 12979 ∨ p = 13873 ∨ p = 17827 ∨ p = 20051 ∨ p = 20563 ∨ p = 21617 ∨
      p = 25097 ∨ p = 26041 ∨ p = 29179 ∨ p = 30931 ∨ p = 31513 ∨ p = 32003 ∨
      p = 32057 ∨ p = 32497 := by dsimp [p]; omega
  have hp : p.Prime := by
    rcases hpList with he | he | he | he | he | he | he | he | he | he | he | he | he | he <;> rw [he] <;> norm_num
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
    rcases binary_prime_cutoff_of_three_dvd_lt_196608 h hZ hS h4 hm h3 hlt hs hd with h | h | h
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
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 196608)
    (he : 32 ∣ n.factorization z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) (hpn : p ∣ n)
    (hp5 : p ≠ 5) (hp13 : p ≠ 13) (hpLt : p < 10207256677) (hp64 : p % 64 ≠ 1) :
    ∃! q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∣ n ∧ p ∣ q + 1 := by
  apply existsUnique_simple_source_of_not_dvd_binary h hS he hp hp2 hpz hpn hp64
  intro hd
  rcases binary_prime_cutoff_of_three_dvd_lt_196608 h hZ hS h4 hm h3 hlt hp hd with h5 | h13 | hge
  · exact hp5 h5
  · exact hp13 h13
  · omega

end OMA.Erdos1052H2BinarySources196608
