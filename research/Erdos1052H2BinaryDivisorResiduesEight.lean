import Erdos1052H2TwoLargeBinaryDivisors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2BinaryDivisorResiduesEight

open scoped BigOperators
open OMA.Erdos1052H2BinaryCutoff122880 (five_and_thirteen_simple_of_three_dvd)
open OMA.Erdos1052H2BinarySupplierPrimeIndex (four_dvd_predecessor_of_even_binary_supplier)
open OMA.Erdos1052H2SmallValuationSources147456 (binary_prime_cutoff_of_three_dvd_lt_147456)
open OMA.Erdos1052H2ThreeDivisibilityIndex24576 (valuation_choices_below_147456_of_three_dvd)
open private binary_factorization no_common_prime_between_binary_factors
  from Erdos1052H2TwoLargeBinaryDivisors

private theorem other_prime_five_mod_eight {N c : ℕ} (hN8 : N % 8 = 1)
    (hc : c.Prime) (hcD : c ∣ N) (hc8 : c % 8 = 5) (hc2 : ¬ c ^ 2 ∣ N)
    (hmod4 : ∀ q, q.Prime → q ∣ N → q % 4 = 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q ≠ c ∧ q % 8 = 5 := by
  by_contra! hn
  have hN : N ≠ 0 := by omega
  have hcMem := Nat.mem_primeFactors.mpr ⟨hc, hcD, hN⟩
  have hcFactor : N.factorization c = 1 := by
    have hPos := hc.factorization_pos_of_dvd hN hcD
    have hLess : ¬ 2 ≤ N.factorization c :=
      fun hh => hc2 ((hc.pow_dvd_iff_le_factorization hN).mpr hh)
    omega
  have hrest : (∏ q ∈ N.primeFactors.erase c, (q : ZMod 8) ^ N.factorization q) = 1 := by
    calc
      _ = ∏ _q ∈ N.primeFactors.erase c, (1 : ZMod 8) := by
        apply Finset.prod_congr rfl
        intro q hq
        obtain ⟨hqne, hqMem⟩ := Finset.mem_erase.mp hq
        obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqMem
        have hq8 : q % 8 = 1 := by
          have hFour := hmod4 q hqp hqd
          have hNot := hn q hqp hqd hqne
          omega
        have hCast : (q : ZMod 8) = (1 : ℕ) :=
          (ZMod.natCast_eq_natCast_iff' q 1 8).mpr (by simpa only [Nat.one_mod] using hq8)
        rw [hCast, Nat.cast_one, one_pow]
      _ = 1 := Finset.prod_const_one
  have hCastN : (N : ZMod 8) = c := by
    calc
      _ = ∏ q ∈ N.primeFactors, (q : ZMod 8) ^ N.factorization q := by
        simpa only [Nat.cast_prod, Nat.cast_pow] using
          congrArg (fun k : ℕ => (k : ZMod 8)) (Nat.prod_primeFactors_pow_factorization hN)
      _ = _ := by
        rw [← Finset.prod_erase_mul _ _ hcMem, hrest, hcFactor, pow_one, one_mul]
  have hSame := (ZMod.natCast_eq_natCast_iff' N c 8).mp hCastN
  omega

private theorem five_dvd_first {p : ℕ} (hp : Odd p) : 5 ∣ 4 ^ p + 1 := by
  apply (ZMod.natCast_eq_zero_iff (4 ^ p + 1) 5).mp
  push_cast
  rw [show (4 : ZMod 5) = -1 by decide, hp.neg_one_pow, neg_add_cancel]

private theorem thirteen_not_dvd_first {p : ℕ} (hp : p.Prime) (hpMin : 4 ≤ p) :
    ¬ 13 ∣ 4 ^ p + 1 := by
  intro hd
  have h3 : ¬ 3 ∣ p := fun h =>
    (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have hpow : (4 : ZMod 13) ^ p = (4 : ZMod 13) ^ (p % 6) := by
    conv_lhs => rw [← Nat.div_add_mod p 6, pow_add, pow_mul,
      show (4 : ZMod 13) ^ (6 : ℕ) = 1 by decide, one_pow, one_mul]
  have hCast := (ZMod.natCast_eq_zero_iff (4 ^ p + 1) 13).mpr hd
  push_cast at hCast
  rw [hpow] at hCast
  rcases hp6 with hw | hw
  · rw [hw] at hCast
    exact (by decide : (4 : ZMod 13) ^ (1 : ℕ) + 1 ≠ 0) hCast
  · rw [hw] at hCast
    exact (by decide : (4 : ZMod 13) ^ (5 : ℕ) + 1 ≠ 0) hCast

/-- At a prime index, the two coprime factors of the binary term each
contain an additional prime congruent to five modulo eight. -/
theorem binary_factors_have_additional_primes_five_mod_eight {p : ℕ}
    (hp : p.Prime) (hpMin : 4 ≤ p)
    (h13 : 13 ∣ 2 ^ (6 * p) + 1) (h25 : ¬ 25 ∣ 2 ^ (6 * p) + 1)
    (h169 : ¬ 169 ∣ 2 ^ (6 * p) + 1) :
    let a : ℕ := 4 ^ p
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      q ∣ a + 1 ∧ r ∣ a * (a - 1) + 1 ∧
      q ≠ 5 ∧ q ≠ 13 ∧ r ≠ 5 ∧ r ≠ 13 ∧ q % 8 = 5 ∧ r % 8 = 5 := by
  dsimp only
  let a : ℕ := 4 ^ p
  have hEq : (a + 1) * (a * (a - 1) + 1) = 2 ^ (6 * p) + 1 := binary_factorization p
  have hA : a + 1 ∣ 2 ^ (6 * p) + 1 := by rw [← hEq]; exact dvd_mul_right _ _
  have hC : a * (a - 1) + 1 ∣ 2 ^ (6 * p) + 1 := by rw [← hEq]; exact dvd_mul_left _ _
  have h5A : 5 ∣ a + 1 := five_dvd_first (hp.odd_of_ne_two (by omega))
  have hno13A : ¬ 13 ∣ a + 1 := thirteen_not_dvd_first hp hpMin
  have hno5C : ¬ 5 ∣ a * (a - 1) + 1 := fun hd =>
    no_common_prime_between_binary_factors (by decide : Nat.Prime 5) h5A hd
  have h13C : 13 ∣ a * (a - 1) + 1 := by
    rw [← hEq] at h13
    exact (((by decide : Nat.Prime 13).dvd_mul).mp h13).resolve_left hno13A
  have h8a : 8 ∣ a := (by decide : 8 ∣ (4 : ℕ) ^ 2).trans (pow_dvd_pow 4 (by omega))
  have h8b := h8a.mul_right (a - 1)
  have four_mod (q : ℕ) (hq : q.Prime) (hd : q ∣ 2 ^ (6 * p) + 1) : q % 4 = 1 := by
    have hd' : q ∣ 2 ^ (2 * (3 * p)) + 1 := by
      simpa only [show 2 * (3 * p) = 6 * p by omega] using hd
    have hFour := four_dvd_predecessor_of_even_binary_supplier (by omega) hq hd'
    have := hq.two_le
    omega
  obtain ⟨q, hq, hqd, hq5, hq8⟩ := other_prime_five_mod_eight (by omega)
    (by decide : Nat.Prime 5) h5A (by decide) (fun hh => h25 (hh.trans hA))
    (fun s hsp hsd => four_mod s hsp (hsd.trans hA))
  obtain ⟨r, hr, hrd, hr13, hr8⟩ := other_prime_five_mod_eight (by omega)
    (by decide : Nat.Prime 13) h13C (by decide) (fun hh => h169 (hh.trans hC))
    (fun s hsp hsd => four_mod s hsp (hsd.trans hC))
  refine ⟨q, r, hq, hr, fun he => no_common_prime_between_binary_factors hq hqd (he ▸ hrd),
    hqd, hrd, hq5, ?_, ?_, hr13, hq8, hr8⟩
  · rintro rfl
    exact hno13A hqd
  · rintro rfl
    exact hno5C hrd

/-- Both large binary prime divisors may be chosen congruent to five
modulo eight in the six-candidate valuation window. -/
theorem two_large_binary_divisors_five_mod_eight {n z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 147456) :
    let a : ℕ := 4 ^ (padicValNat 2 n / 6)
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      q ∣ a + 1 ∧ r ∣ a * (a - 1) + 1 ∧
      10207256677 ≤ q ∧ 10207256677 ≤ r ∧ q % 8 = 5 ∧ r % 8 = 5 := by
  dsimp only
  let p := padicValNat 2 n / 6
  have hmIndex : padicValNat 2 n = 6 * p := by dsimp [p]; omega
  have hcases := valuation_choices_below_147456_of_three_dvd h hZ hS h4 hm h3 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  have hpMin : 4 ≤ p := by dsimp [p]; omega
  have hpList : p = 12979 ∨ p = 13873 ∨ p = 17827 ∨ p = 20051 ∨ p = 20563 ∨ p = 21617 := by
    dsimp [p]
    omega
  have hp : p.Prime := by rcases hpList with he | he | he | he | he | he <;> rw [he] <;> norm_num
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
    rcases binary_prime_cutoff_of_three_dvd_lt_147456 h hZ hS h4 hm h3 hlt hs hd with h | h | h
    · exact (h5 h).elim
    · exact (h13 h).elim
    · exact h
  exact ⟨q, r, hq, hr, hqr, hqd, hrd, bound q hq hBq hq5 hq13,
    bound r hr hBr hr5 hr13, hq8, hr8⟩

end OMA.Erdos1052H2BinaryDivisorResiduesEight
