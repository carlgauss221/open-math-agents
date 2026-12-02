import Erdos1052Z11NearSophieSuccessorRows
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.Erdos1052Z11NineTwoBinarySophieResidual

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 40000

private def modulus : ℕ := sophieNormalizedBlock 39937 false

private def squareSteps (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | steps + 1, x => squareSteps m steps (x * x % m)

private theorem squareSteps_cast (m steps x : ℕ) :
    (squareSteps m steps x : ZMod m) = (x : ZMod m) ^ ((2 : ℕ) ^ steps) := by
  induction steps generalizing x with
  | zero => simp [squareSteps]
  | succ steps ih =>
    simp only [squareSteps, ih, ZMod.natCast_mod, Nat.cast_mul]
    rw [pow_succ', pow_mul, pow_two]

private def squareBatches (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | batches + 1, x => squareBatches m batches (squareSteps m 512 x)

private theorem squareBatches_cast (m batches x : ℕ) :
    (squareBatches m batches x : ZMod m) = (x : ZMod m) ^ ((2 : ℕ) ^ (batches * 512)) := by
  induction batches generalizing x with
  | zero => simp [squareBatches]
  | succ batches ih =>
    simp only [squareBatches, ih, squareSteps_cast, ← pow_mul, ← pow_add]
    rw [Nat.succ_mul, Nat.add_comm]

private def firstResidue : ℕ := squareBatches modulus 39 (squareSteps modulus 1 3)
private def secondResidue : ℕ := squareBatches modulus 39 firstResidue

private theorem firstResidue_cast :
    (firstResidue : ZMod modulus) = (3 : ZMod modulus) ^ ((2 : ℕ) ^ 19969) := by
  simp only [firstResidue, squareBatches_cast, squareSteps_cast, ← pow_mul, ← pow_add]
  rfl

private theorem secondResidue_cast :
    (secondResidue : ZMod modulus) = (3 : ZMod modulus) ^ ((2 : ℕ) ^ 39937) := by
  simp only [secondResidue, squareBatches_cast, firstResidue_cast, ← pow_mul, ← pow_add]

private theorem residue_ne : firstResidue % modulus ≠ secondResidue % modulus := by
  decide +kernel

/-- A base-three Fermat witness for the negative Sophie block at half-index 39937.
The exponent of the Fermat test is a difference of powers of two, so the
certificate uses only modular squaring. -/
theorem sophie_negative_39937_not_prime : ¬ (sophieNormalizedBlock 39937 false).Prime := by
  change ¬ modulus.Prime
  intro hPrime
  let _ : Fact modulus.Prime := ⟨hPrime⟩
  have hSmall : 3 < modulus := by decide +kernel
  have hThree : (3 : ZMod modulus) ≠ 0 := by
    intro hz
    change ((3 : ℕ) : ZMod modulus) = 0 at hz
    exact hSmall.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 modulus).mp hz))
  have hExponent : (2 : ℕ) ^ 39937 = modulus - 1 + 2 ^ 19969 := by decide +kernel
  have hEqual : (secondResidue : ZMod modulus) = (firstResidue : ZMod modulus) := by
    rw [secondResidue_cast, firstResidue_cast, hExponent, pow_add,
      ZMod.pow_card_sub_one_eq_one hThree, one_mul]
  exact residue_ne ((ZMod.natCast_eq_natCast_iff' firstResidue secondResidue modulus).mp hEqual.symm)

#print axioms sophie_negative_39937_not_prime

end OMA.Erdos1052Z11NineTwoBinarySophieResidual
