import Mathlib.FieldTheory.Finite.Basic

namespace OMA.Erdos1052Z11ElevenSeedFermat

/-- Apply the eleventh-power map repeatedly, reducing before each new step. -/
def powElevenMod (q : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r =>
    match (r ^ 11) % q with
    | 0 => 0
    | v + 1 => powElevenMod q k (v + 1)

private theorem pow_eleven_mod_zero_residue (q k : ℕ) : powElevenMod q k 0 = 0 := by
  cases k <;> simp [powElevenMod]

private theorem pow_eleven_mod_succ (q k r : ℕ) :
    powElevenMod q (k + 1) r = powElevenMod q k ((r ^ 11) % q) := by
  cases h : (r ^ 11) % q with
  | zero => simp only [powElevenMod, h, pow_eleven_mod_zero_residue]
  | succ v => simp only [powElevenMod, h]

theorem pow_eleven_mod_modEq (q k r : ℕ) :
    powElevenMod q k r ≡ r ^ (11 ^ k) [MOD q] := by
  induction k generalizing r with
  | zero => simp [powElevenMod, Nat.ModEq]
  | succ k ih =>
    calc
      powElevenMod q (k + 1) r ≡ ((r ^ 11) % q) ^ (11 ^ k) [MOD q] := by
        rw [pow_eleven_mod_succ]
        exact ih _
      _ ≡ (r ^ 11) ^ (11 ^ k) [MOD q] := (Nat.mod_modEq (r ^ 11) q).pow _
      _ = r ^ (11 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ (11 : ℕ), Nat.mul_comm (11 : ℕ) (11 ^ k)]

/-- Check normalization, the Fermat base, and the disagreement between the residues. -/
def elevenFermatCheck (t a : ℕ) : Bool :=
  let q := (1 + 11 ^ (2 * t)) / 122
  decide (0 < a ∧ a < q ∧ 122 ∣ 1 + 11 ^ (2 * t) ∧
    powElevenMod q (2 * t) a % q ≠ (a ^ 121) % q)

theorem eleven_seed_not_prime_of_fermat_check {t a : ℕ}
    (hChecked : elevenFermatCheck t a = true) :
    ¬ Nat.Prime ((1 + 11 ^ (2 * t)) / 122) := by
  let q := (1 + 11 ^ (2 * t)) / 122
  intro hPrime
  change q.Prime at hPrime
  change decide (0 < a ∧ a < q ∧ 122 ∣ 1 + 11 ^ (2 * t) ∧
    powElevenMod q (2 * t) a % q ≠ (a ^ 121) % q) = true at hChecked
  obtain ⟨ha, haLt, hDvd, hDifferent⟩ := of_decide_eq_true hChecked
  have hNormalized : 122 * q = 1 + 11 ^ (2 * t) := Nat.mul_div_cancel' hDvd
  have hExp : 11 ^ (2 * t) = 122 * (q - 1) + 121 := by
    have hPos := hPrime.pos
    omega
  have hCoprime : a.Coprime q :=
    (hPrime.coprime_iff_not_dvd.mpr fun h => haLt.not_ge (Nat.le_of_dvd ha h)).symm
  have hFermat : a ^ (q - 1) ≡ 1 [MOD q] :=
    Nat.ModEq.pow_card_sub_one_eq_one hPrime hCoprime
  have hMultiple : a ^ (122 * (q - 1)) ≡ 1 [MOD q] := by
    rw [Nat.mul_comm 122 (q - 1), pow_mul]
    simpa only [one_pow] using hFermat.pow 122
  have hIdentity : a ^ (11 ^ (2 * t)) ≡ a ^ 121 [MOD q] := by
    rw [hExp, pow_add]
    simpa only [one_mul] using hMultiple.mul (Nat.ModEq.refl (a ^ 121))
  exact hDifferent ((pow_eleven_mod_modEq q (2 * t) a).trans hIdentity)

set_option maxRecDepth 12000
set_option exponentiation.threshold 800

theorem eleven_seed_191_not_prime :
    ¬ Nat.Prime ((1 + 11 ^ (2 * 191)) / 122) :=
  eleven_seed_not_prime_of_fermat_check (a := 2) (by decide +kernel)

theorem eleven_seed_193_not_prime :
    ¬ Nat.Prime ((1 + 11 ^ (2 * 193)) / 122) :=
  eleven_seed_not_prime_of_fermat_check (a := 2) (by decide +kernel)

#print axioms pow_eleven_mod_modEq
#print axioms eleven_seed_not_prime_of_fermat_check
#print axioms eleven_seed_191_not_prime
#print axioms eleven_seed_193_not_prime

end OMA.Erdos1052Z11ElevenSeedFermat
