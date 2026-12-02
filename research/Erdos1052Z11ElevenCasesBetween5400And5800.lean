import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarEighteenElevenHalfCases
import Erdos1052Z11ElevenHalfDivisorChecksThrough2799
import Erdos1052Z11ElevenHalfDivisorChecksThrough2899

namespace OMA.Erdos1052Z11ElevenCasesBetween5400And5800

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough2799 (eleven_half_has_small_divisor_through2799)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough2899 (eleven_half_has_small_divisor_through2899)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- Exact small divisors of the normalized eleven seed leave seven values
in the eleven-exponent interval from 5400 through 5799. -/
theorem core45_eleven_exponent_cases_between_5400_5800 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 5400 ≤ n.factorization 11) (heHi : n.factorization 11 < 5800) :
    n.factorization 11 ∈ ([5594, 5606, 5674, 5686, 5702, 5714, 5758] : List ℕ) := by
  let e := n.factorization 11
  change 5400 ≤ e at heLo
  change e < 5800 at heHi
  change e % 4 = 2 at he4
  change e ∈ ([5594, 5606, 5674, 5686, 5702, 5714, 5758] : List ℕ)
  have hHalf := (core45_eleven_half_cases_of_lt_122779 h hS hm4 he4 hb hCore
    (show e < 122779 by omega)).2
  change (e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2 at hHalf
  have hPrime : (e / 2).Prime := by
    rcases hHalf with hPrime | hSquare | hProduct | hSquare
    · exact hPrime
    · omega
    · omega
    · omega
  have hDouble : 2 * (e / 2) = e := by omega
  have hExcluded {d : ℕ} (hd : 1 < d) (hSmall : d < 25364273089539473407)
      (hDvd : d ∣ (1 + 11 ^ (2 * (e / 2))) / 122) : False := by
    rw [hDouble] at hDvd
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd hSmall).2 hDvd
  by_cases hMid : e < 5600
  · rcases eleven_half_has_small_divisor_through2799 (by omega : 2700 ≤ e / 2)
        (by omega : e / 2 < 2800) hPrime with hCase | ⟨d, hd, hSmall, hDvd⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase ⊢
      omega
    · exact (hExcluded hd hSmall hDvd).elim
  · rcases eleven_half_has_small_divisor_through2899 (by omega : 2800 ≤ e / 2)
        (by omega : e / 2 < 2900) hPrime with hCases | ⟨d, hd, hSmall, hDvd⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
      omega
    · exact (hExcluded hd hSmall hDvd).elim

#print axioms core45_eleven_exponent_cases_between_5400_5800

end OMA.Erdos1052Z11ElevenCasesBetween5400And5800
