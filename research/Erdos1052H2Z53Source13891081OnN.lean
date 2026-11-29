import Erdos1052H2SmallDivisorSimpleSource
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2Z53Source13891081OnN

open OMA.Erdos1052H2SmallDivisorSimpleSource (existsUnique_simple_source_of_not_dvd_binary)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

/-- The binary term could supply 13891081 only in the excluded
valuation residue class ten modulo twenty. -/
theorem not_dvd_binary_of_mod_twenty {m : ℕ} (hm : m % 20 ≠ 10) :
    ¬ 13891081 ∣ 2 ^ m + 1 := by
  intro hd
  let a : ZMod 13891081 := 9200896
  have hBase : (2 : ZMod 13891081) ^ (347277 : ℕ) = a := by
    have h := squarePower_modEq 13891081 2 19 347277 (by decide)
    have hCalc : squarePower 13891081 2 19 347277 = 9200896 := by decide
    rw [hCalc] at h
    have hCast := (ZMod.natCast_eq_natCast_iff 9200896 (2 ^ (347277 : ℕ)) 13891081).mpr h
    simpa only [a, Nat.cast_pow, Nat.cast_ofNat] using hCast.symm
  have hroot := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) 13891081).mpr hd
  push_cast at hroot
  have hneg : (2 : ZMod 13891081) ^ m = -1 := eq_neg_of_add_eq_zero_left hroot
  have hApow : a ^ m = -1 := by
    rw [← hBase, ← pow_mul, Nat.mul_comm 347277 m, pow_mul, hneg]
    exact (by decide : Odd (347277 : ℕ)).neg_one_pow
  have hperiod : a ^ (20 : ℕ) = 1 := by decide
  have hModPow : a ^ m = a ^ (m % 20) := by
    conv_lhs => rw [← Nat.div_add_mod m 20, pow_add, pow_mul, hperiod, one_pow, one_mul]
  have hcheck : ∀ r < 20, a ^ r = -1 → r = 10 := by decide
  exact hm (hcheck (m % 20) (Nat.mod_lt _ (by decide)) (hModPow ▸ hApow))

/-- Under the full H2 modulus assumptions, the prime 13891081 has a
unique simple source whenever it divides n. -/
theorem unique_simple_source_of_13891081 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : 32 ∣ n.factorization 53) (h20 : padicValNat 2 n % 20 ≠ 10)
    (hd : 13891081 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ∣ n ∧ 13891081 ∣ p + 1 :=
  existsUnique_simple_source_of_not_dvd_binary h hS he (by norm_num)
    (by decide) (by decide) hd (by decide) (not_dvd_binary_of_mod_twenty h20)

end OMA.Erdos1052H2Z53Source13891081OnN
