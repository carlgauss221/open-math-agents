import Erdos1052Z11NineSingleElevenFermatSegments
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSingleElevenHighFermatRows

open OMA.Erdos1052Z11NineSingleElevenFermatSegments
open private powMod from Erdos1052Z11NearPrimeElevenPeriodicRows

set_option Elab.async false

theorem high_pow_mod_two_extend {modulus width exponent chunk nextPrefix prior next : ℕ}
    (hPrefix : exponent * 2 ^ width + chunk = nextPrefix)
    (hPrior : powMod 2 modulus exponent = prior)
    (hStep : fermatPush modulus width prior chunk = next) :
    powMod 2 modulus nextPrefix = next := by
  rw [← hPrefix]
  exact pow_mod_two_extend hPrior hStep

theorem high_eleven_seed_not_prime_of_residue {t modulus exponent residue : ℕ}
    (hModulus : (1 + 11 ^ (2 * t)) / 122 = modulus)
    (hExponent : exponent = modulus - 1) (hSize : 2 < modulus)
    (hResidue : powMod 2 modulus exponent = residue) (hBad : residue ≠ 1) :
    ¬ Nat.Prime ((1 + 11 ^ (2 * t)) / 122) := by
  apply eleven_seed_not_prime_of_final_residue (residue := residue)
  · rwa [hModulus]
  · rwa [hModulus, ← hExponent]
  · exact hBad

#print axioms high_pow_mod_two_extend
#print axioms high_eleven_seed_not_prime_of_residue

end OMA.Erdos1052Z11NineSingleElevenHighFermatRows
