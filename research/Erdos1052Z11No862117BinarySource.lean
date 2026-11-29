import Erdos1052Z11Index71843Exclusion
import Mathlib.GroupTheory.OrderOfElement
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11No862117BinarySource

open scoped BigOperators
open OMA.Erdos1052Z11Index71843Exclusion
  (index_71843_not_dvd_half index_71843_not_dvd_valuation_half)
open private prime_71843 from Erdos1052Z11Index71843Exclusion
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

private theorem mod_pow {e r : ℕ} (he : e < 2 ^ 19)
    (hr : squarePower 862117 2 19 e = r) :
    (2 : ZMod 862117) ^ e = (r : ZMod 862117) := by
  have hMod : 2 ^ e ≡ r [MOD 862117] := by
    rw [← hr]
    exact (squarePower_modEq 862117 2 19 e he).symm
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.natCast_eq_natCast_iff (2 ^ e) r 862117).mpr hMod

/-- The index of the binary residue needed for the supplier test. -/
theorem orderOf_two_mod_862117 : orderOf (2 : ZMod 862117) = 287372 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_ ?_
  · simpa only [Nat.cast_one] using (mod_pow (e := 287372) (r := 1) (by decide) (by decide))
  · intro p hp hpD
    have hpD' : p ∣ 4 * 71843 := hpD
    rcases hp.dvd_mul.mp hpD' with h | h
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) h
      have hEq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      subst p
      change (2 : ZMod 862117) ^ 143686 ≠ 1
      rw [mod_pow (e := 143686) (r := 862116) (by decide) (by decide)]
      decide
    · have hEq := (Nat.prime_dvd_prime_iff_eq hp prime_71843).mp h
      subst p
      change (2 : ZMod 862117) ^ 4 ≠ 1
      decide

private theorem index_dvd_of_binary_factor {m : ℕ} (hd : 862117 ∣ 2 ^ m + 1) :
    71843 ∣ m / 2 := by
  have hzero := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) 862117).mpr hd
  have hz : (2 : ZMod 862117) ^ m + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hzero
  have hneg : (2 : ZMod 862117) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have hPow : (2 : ZMod 862117) ^ (2 * m) = 1 := by
    rw [Nat.mul_comm 2 m, pow_mul, hneg]
    norm_num
  have hOrder := orderOf_dvd_of_pow_eq_one hPow
  rw [orderOf_two_mod_862117] at hOrder
  obtain ⟨k, hk⟩ := hOrder
  exact ⟨k, by omega⟩

/-- The binary term in a repeated-11 balance cannot supply 862117. -/
theorem no_862117_binary_source {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ¬ 862117 ∣ 2 ^ m + 1 :=
  fun hd => index_71843_not_dvd_half hP E hm4 (index_dvd_of_binary_factor hd)

/-- The same exclusion at the two-adic valuation of a unitary-perfect integer. -/
theorem no_862117_binary_source_of_unitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) : ¬ 862117 ∣ 2 ^ padicValNat 2 n + 1 :=
  fun hd => index_71843_not_dvd_valuation_half h hS hm4 (index_dvd_of_binary_factor hd)

end OMA.Erdos1052Z11No862117BinarySource
