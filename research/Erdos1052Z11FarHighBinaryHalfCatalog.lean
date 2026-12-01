import Erdos1052Z11FarHighBinaryProfiles
import Erdos1052Z11FarHighBinaryDivisorCertificate
import Erdos1052Z11FarSevenLargeBinaryBound
import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11BinaryHalfModEight

namespace OMA.Erdos1052Z11FarHighBinaryHalfCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarHighBinaryProfiles (core45_far_high_binary_counts_and_prime_halves)
open OMA.Erdos1052Z11FarSevenLargeBinaryBound (core45_far_m_lt_104218_at_seven_large)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11FarHighBinaryDivisorCertificate
  (farHighBinarySurvivors far_high_binary_half_index_cases)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

/-- In the high binary window, the small-divisor witnesses restrict the
binary half-index to the checked catalog after the modulo-eight exclusion. -/
theorem core45_far_high_binary_half_mem {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 48494 ≤ padicValNat 2 n → padicValNat 2 n / 2 ∈ farHighBinarySurvivors := by
  intro P T hCount hm
  obtain ⟨_, _, _, hsPrime, _⟩ :=
    core45_far_high_binary_counts_and_prime_halves h hS hm4 he4 hb hCore hAbsent hCount hm
  have hmHi := core45_far_m_lt_104218_at_seven_large h hS hm4 he4 hb hCore hAbsent hCount
  have hsMod := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  refine (far_high_binary_half_index_cases hsPrime (by omega) (by omega) hsMod).resolve_right ?_
  rintro ⟨d, hd, hdHi, hdDvd⟩
  rw [show 2 * (padicValNat 2 n / 2) = padicValNat 2 n by omega] at hdDvd
  exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
    (hdHi.trans (by decide +kernel))).1 hdDvd

#print axioms core45_far_high_binary_half_mem

end OMA.Erdos1052Z11FarHighBinaryHalfCatalog
