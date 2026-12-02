import Erdos1052Z11NearPrimeElevenPeriodicRows
import Mathlib.FieldTheory.Finite.Basic
import Erdos1052Z11PowTwoMod
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSingleElevenFermatSegments

open OMA.Erdos1052Z11PowTwoMod (powTwoMod pow_two_mod_modEq)
open private powMod powMod_eq from Erdos1052Z11NearPrimeElevenPeriodicRows

set_option Elab.async false

/-- Append a block of binary digits to the exponent in a modular power. -/
def fermatPush (modulus width prior chunk : ℕ) : ℕ :=
  (powTwoMod modulus width prior * powMod 2 modulus chunk) % modulus

theorem pow_mod_two_extend {modulus exponent width chunk prior next : ℕ}
    (hPrior : powMod 2 modulus exponent = prior)
    (hStep : fermatPush modulus width prior chunk = next) :
    powMod 2 modulus (exponent * 2 ^ width + chunk) = next := by
  have hPrefix : prior ≡ (2 : ℕ) ^ exponent [MOD modulus] := by
    rw [← hPrior, powMod_eq]
    exact Nat.mod_modEq _ _
  have hShift : powTwoMod modulus width prior ≡ ((2 : ℕ) ^ exponent) ^ (2 ^ width) [MOD modulus] :=
    (pow_two_mod_modEq modulus width prior).trans (hPrefix.pow _)
  have hChunk : powMod 2 modulus chunk ≡ (2 : ℕ) ^ chunk [MOD modulus] := by
    rw [powMod_eq]
    exact Nat.mod_modEq _ _
  calc
    _ = ((((2 : ℕ) ^ exponent) ^ (2 ^ width)) * 2 ^ chunk) % modulus := by
      rw [powMod_eq, pow_add, pow_mul]
    _ = fermatPush modulus width prior chunk := (hShift.mul hChunk).symm
    _ = next := hStep

theorem eleven_seed_not_prime_of_final_residue {t residue : ℕ}
    (hSize : 2 < (1 + 11 ^ (2 * t)) / 122)
    (hResidue : powMod 2 ((1 + 11 ^ (2 * t)) / 122) (((1 + 11 ^ (2 * t)) / 122) - 1) = residue)
    (hBad : residue ≠ 1) :
    ¬ Nat.Prime ((1 + 11 ^ (2 * t)) / 122) := by
  let q := (1 + 11 ^ (2 * t)) / 122
  intro hPrime
  change q.Prime at hPrime
  change 2 < q at hSize
  change powMod 2 q (q - 1) = residue at hResidue
  have hCoprime : (2 : ℕ).Coprime q :=
    (hPrime.coprime_iff_not_dvd.mpr fun hd => hSize.not_ge (Nat.le_of_dvd (by decide) hd)).symm
  have hFermat := Nat.ModEq.pow_card_sub_one_eq_one hPrime hCoprime
  change (2 : ℕ) ^ (q - 1) % q = 1 % q at hFermat
  rw [powMod_eq, hFermat, Nat.mod_eq_of_lt (by omega : 1 < q)] at hResidue
  exact hBad hResidue.symm

#print axioms pow_mod_two_extend
#print axioms eleven_seed_not_prime_of_final_residue

end OMA.Erdos1052Z11NineSingleElevenFermatSegments
