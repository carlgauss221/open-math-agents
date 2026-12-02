import Erdos1052Z11ElevenSeed2998Data
import Erdos1052Z11ElevenFermatCarryChunks
import Mathlib.Data.ZMod.Basic
import Batteries.Tactic.OpenPrivate

/-! Verification of the modular powering certificates for the eleven seed at exponent 2998. -/

namespace OMA.Erdos1052Z11ElevenSeed2998Carry

open OMA.Erdos1052Z11ElevenSeed2998Data (normalizedElevenSeed2998)
open OMA.Erdos1052Z11ElevenFermatCarryChunks
  (FermatCarryChunk fermatCarryChecks fermatCarryExponent fermatCarryLast)
open private carried_modEq from Erdos1052Z11ElevenFermatCarryChunks

set_option maxRecDepth 15000
set_option exponentiation.threshold 11000

def ElevenSeed2998PowerEq (exponent residue : ℕ) : Prop :=
  (2 : ZMod normalizedElevenSeed2998) ^ exponent = (residue : ZMod normalizedElevenSeed2998)

def ElevenSeed2998BaseTwoFermat : Prop :=
  (2 : ZMod normalizedElevenSeed2998) ^ (normalizedElevenSeed2998 - 1) = 1

def ElevenSeed2998FactorUnit (q : ℕ) : Prop :=
  IsUnit ((2 : ZMod normalizedElevenSeed2998) ^ ((normalizedElevenSeed2998 - 1) / q) - 1)

/-- The last checked checkpoint gives the base-two power in the residue ring. -/
theorem pow_eq_of_eleven_seed_2998_carry {exponent residue : ℕ} {chunks : List FermatCarryChunk}
    (hChunks : fermatCarryChecks normalizedElevenSeed2998 1 chunks)
    (hExp : fermatCarryExponent 0 chunks = exponent) (hRes : fermatCarryLast 1 chunks = residue) :
    ElevenSeed2998PowerEq exponent residue := by
  have hInitial : Nat.ModEq normalizedElevenSeed2998 1 ((2 : ℕ) ^ 0) := by rw [pow_zero]
  have hFinal := carried_modEq hChunks hInitial
  rw [hExp, hRes] at hFinal
  unfold ElevenSeed2998PowerEq
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hFinal).symm

/-- Coprimality of a checked residue minus one gives the corresponding BLS unit. -/
theorem is_unit_of_eleven_seed_2998_residue {q residue : ℕ}
    (hPow : ElevenSeed2998PowerEq ((normalizedElevenSeed2998 - 1) / q) residue)
    (hPos : 1 ≤ residue) (hCoprime : (residue - 1).Coprime normalizedElevenSeed2998) :
    ElevenSeed2998FactorUnit q := by
  unfold ElevenSeed2998PowerEq at hPow
  unfold ElevenSeed2998FactorUnit
  rw [hPow, ← Nat.cast_one, ← Nat.cast_sub hPos]
  exact (ZMod.isUnit_iff_coprime _ _).mpr hCoprime

end OMA.Erdos1052Z11ElevenSeed2998Carry
