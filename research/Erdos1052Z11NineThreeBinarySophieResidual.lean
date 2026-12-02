import Erdos1052Z11NineTwoBinarySophieResidual
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinarySophieResidual

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open private squareSteps squareBatches squareSteps_cast squareBatches_cast
  from Erdos1052Z11NineTwoBinarySophieResidual

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 40000

private def modulus : ℕ := sophieNormalizedBlock 39937 true

private def firstResidue : ℕ := squareBatches modulus 39 (squareSteps modulus 1 3)
private def secondResidue : ℕ := squareBatches modulus 39 firstResidue

private theorem firstResidue_cast :
    (firstResidue : ZMod modulus) = (3 : ZMod modulus) ^ ((2 : ℕ) ^ 19969) := by
  simp only [firstResidue, squareBatches_cast, squareSteps_cast, ← pow_mul, ← pow_add]
  rfl

private theorem secondResidue_cast :
    (secondResidue : ZMod modulus) = (3 : ZMod modulus) ^ ((2 : ℕ) ^ 39937) := by
  simp only [secondResidue, squareBatches_cast, firstResidue_cast, ← pow_mul, ← pow_add]

private theorem residue_ne : (firstResidue * secondResidue) % modulus ≠ 81 % modulus := by
  decide +kernel

/-- At a prime normalized positive Sophie block, the two powers of three
obtained by modular squaring would have product 81 by Fermat's theorem. -/
theorem sophie_positive_39937_not_prime : ¬ (sophieNormalizedBlock 39937 true).Prime := by
  change ¬ modulus.Prime
  intro hPrime
  let _ : Fact modulus.Prime := ⟨hPrime⟩
  have hSmall : 3 < modulus := by decide +kernel
  have hThree : (3 : ZMod modulus) ≠ 0 := by
    intro hz
    change ((3 : ℕ) : ZMod modulus) = 0 at hz
    exact hSmall.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 modulus).mp hz))
  have hExponent : (2 : ℕ) ^ 19969 + 2 ^ 39937 = (modulus - 1) * 5 + 4 := by
    decide +kernel
  have hProduct : ((firstResidue * secondResidue : ℕ) : ZMod modulus) = (81 : ℕ) := calc
    _ = (3 : ZMod modulus) ^ ((2 : ℕ) ^ 19969 + 2 ^ 39937) := by
      rw [Nat.cast_mul, firstResidue_cast, secondResidue_cast, pow_add]
    _ = (3 : ZMod modulus) ^ 4 := by
      rw [hExponent, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hThree, one_pow, one_mul]
    _ = _ := (Nat.cast_pow 3 4).symm
  exact residue_ne ((ZMod.natCast_eq_natCast_iff' (firstResidue * secondResidue) 81 modulus).mp hProduct)

#print axioms sophie_positive_39937_not_prime

end OMA.Erdos1052Z11NineThreeBinarySophieResidual
