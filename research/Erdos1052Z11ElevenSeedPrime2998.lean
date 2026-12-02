import Erdos1052BLSFactorList
import Erdos1052BLSAuxiliaryPrimes2998
import Erdos1052P660Certificate
import Erdos1052Z11ElevenSeed2998Certificates

namespace OMA.Erdos1052Z11ElevenSeedPrime2998

open OMA.Erdos1052BLSFactorList (prime_of_bls_factor_list)
open OMA.Erdos1052BLSAuxiliaryPrimes2998 (blsAuxiliaryFactors2998 bls_auxiliary_factors_prime2998)
open OMA.Erdos1052ElementaryECPP (p660Factor prime_660_digit_factor)
open OMA.Erdos1052Z11ElevenSeed2998Data
  (normalizedElevenSeed2998 elevenSeed2998OddFactors eleven_seed_2998_bls_numeric)
open OMA.Erdos1052Z11ElevenSeed2998Certificates
  (two_fermat_at_2998 eleven_seed_2998_odd_factor_units)

set_option maxRecDepth 18000
set_option exponentiation.threshold 4000
set_option maxHeartbeats 12000000

private theorem auxiliary_factor_list_eq :
    elevenSeed2998OddFactors.filter (fun r => decide (r.1 ≠ p660Factor)) =
      blsAuxiliaryFactors2998 := by
  decide +kernel

private theorem certified_odd_factors :
    ∀ r ∈ elevenSeed2998OddFactors, r.1.Prime := by
  intro r hr
  by_cases h : r.1 = p660Factor
  · exact h.symm ▸ prime_660_digit_factor
  · apply bls_auxiliary_factors_prime2998 r
    rw [← auxiliary_factor_list_eq]
    exact List.mem_filter.mpr ⟨hr, decide_eq_true h⟩

/-- The normalized eleven seed at exponent 2998 is prime. -/
theorem normalized_eleven_seed_prime_2998 : ((1 + 11 ^ (2998 : ℕ)) / 122).Prime := by
  change normalizedElevenSeed2998.Prime
  obtain ⟨hn, hD, hSize, hGap⟩ := eleven_seed_2998_bls_numeric
  exact prime_of_bls_factor_list (2 : ZMod normalizedElevenSeed2998) elevenSeed2998OddFactors
    hn hD hSize hGap certified_odd_factors two_fermat_at_2998 eleven_seed_2998_odd_factor_units

#print axioms normalized_eleven_seed_prime_2998

end OMA.Erdos1052Z11ElevenSeedPrime2998
