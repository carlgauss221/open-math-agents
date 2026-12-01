import Erdos1052Z11ElevenSeedCompositenessThrough10179Data
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenFermatCarryChunks

open OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179
  (elevenSeedFermatCheck normalizedElevenSeed)
open private FermatCheck from Erdos1052Z11CompositeSeedBlocksThrough1294
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

/-- Advance the base-two modular power by the bits of a digit. -/
private def squarePowerFrom (m start : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => start
  | width + 1, digit =>
    let r := squarePowerFrom m start width (digit / 2)
    (r * r * (if digit % 2 = 1 then 2 else 1)) % m

private theorem square_power_from_modEq {m start exponent width digit : ℕ}
    (hStart : start ≡ (2 : ℕ) ^ exponent [MOD m]) (hDigit : digit < 2 ^ width) :
    squarePowerFrom m start width digit ≡ (2 : ℕ) ^ (exponent * 2 ^ width + digit) [MOD m] := by
  induction width generalizing digit with
  | zero =>
    have hd : digit = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hDigit
    simpa only [squarePowerFrom, hd, pow_zero, Nat.mul_one, Nat.add_zero] using hStart
  | succ width ih =>
    have hHalf : digit / 2 < 2 ^ width := by
      rw [pow_succ] at hDigit
      omega
    have hBit : (if digit % 2 = 1 then (2 : ℕ) else 1) = 2 ^ (digit % 2) := by
      by_cases h : digit % 2 = 1
      · simp only [h, if_true, pow_one]
      · have hZero : digit % 2 = 0 := by omega
        simp only [hZero, Nat.zero_ne_one, if_false, pow_zero]
    have hExponent :
        (exponent * 2 ^ width + digit / 2) + (exponent * 2 ^ width + digit / 2) +
            digit % 2 = exponent * 2 ^ (width + 1) + digit := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
      omega
    have hPrevious := ih hHalf
    have hNext := (hPrevious.mul hPrevious).mul (Nat.ModEq.refl (if digit % 2 = 1 then 2 else 1))
    exact (Nat.mod_modEq _ m).trans (by
      simpa only [hBit, ← pow_add, hExponent] using hNext)

structure FermatCarryChunk where
  width : ℕ
  digit : ℕ
  residue : ℕ

def fermatCarryChunkCheck (modulus start : ℕ) (c : FermatCarryChunk) : Bool :=
  decide (c.digit < 2 ^ c.width ∧ squarePowerFrom modulus start c.width c.digit = c.residue)

def fermatCarryChecks (modulus : ℕ) : ℕ → List FermatCarryChunk → Prop
  | _, [] => True
  | start, c :: cs =>
    fermatCarryChunkCheck modulus start c = true ∧ fermatCarryChecks modulus c.residue cs

def fermatCarryExponent : ℕ → List FermatCarryChunk → ℕ
  | exponent, [] => exponent
  | exponent, c :: cs => fermatCarryExponent (exponent * 2 ^ c.width + c.digit) cs

def fermatCarryLast : ℕ → List FermatCarryChunk → ℕ
  | start, [] => start
  | _, c :: cs => fermatCarryLast c.residue cs

private theorem carried_modEq {m start exponent : ℕ} {chunks : List FermatCarryChunk}
    (hChunks : fermatCarryChecks m start chunks)
    (hStart : start ≡ (2 : ℕ) ^ exponent [MOD m]) :
    fermatCarryLast start chunks ≡ (2 : ℕ) ^ fermatCarryExponent exponent chunks [MOD m] := by
  induction chunks generalizing start exponent with
  | nil => exact hStart
  | cons c cs ih =>
    obtain ⟨hChunk, hRest⟩ := hChunks
    obtain ⟨hDigit, hResidue⟩ := of_decide_eq_true hChunk
    have hAdvance := square_power_from_modEq hStart hDigit
    rw [hResidue] at hAdvance
    exact ih hRest hAdvance

/-- The verified checkpoints give the same base-two Fermat test as the
existing modular powering definition. -/
theorem eleven_seed_fermat_of_carry_chunks {t : ℕ} {chunks : List FermatCarryChunk}
    (hValid : fermatCarryChecks (normalizedElevenSeed t) 1 chunks)
    (hExp : fermatCarryExponent 0 chunks = normalizedElevenSeed t - 1)
    (hResidue : fermatCarryLast 1 chunks % normalizedElevenSeed t ≠ 1 % normalizedElevenSeed t)
    (hBits : normalizedElevenSeed t - 1 < 2 ^ (7 * t)) :
    elevenSeedFermatCheck t := by
  have hInitial : (1 : ℕ) ≡ (2 : ℕ) ^ 0 [MOD normalizedElevenSeed t] := by
    rw [pow_zero]
  have hFinal := carried_modEq hValid hInitial
  rw [hExp] at hFinal
  have hSquare := squarePower_modEq (normalizedElevenSeed t) 2 (7 * t)
    (normalizedElevenSeed t - 1) hBits
  have hEq := hFinal.trans hSquare.symm
  change FermatCheck (normalizedElevenSeed t) 2 (7 * t)
  exact ⟨hBits, fun hOne => hResidue (hEq.trans hOne)⟩

#print axioms eleven_seed_fermat_of_carry_chunks

end OMA.Erdos1052Z11ElevenFermatCarryChunks
