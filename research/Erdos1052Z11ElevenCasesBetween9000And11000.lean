import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarEighteenElevenHalfCases
import Erdos1052Z11ElevenHalfDivisorChecksThrough4699
import Erdos1052Z11ElevenHalfDivisorChecksThrough4899
import Erdos1052Z11ElevenHalfDivisorChecksThrough5099
import Erdos1052Z11ElevenHalfDivisorChecksThrough5299
import Erdos1052Z11ElevenHalfDivisorChecksThrough5499

namespace OMA.Erdos1052Z11ElevenCasesBetween9000And11000

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4699 (eleven_half_has_small_divisor_through4699)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4899 (eleven_half_has_small_divisor_through4899)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5099 (eleven_half_has_small_divisor_through5099)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5299 (eleven_half_has_small_divisor_through5299)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5499 (eleven_half_has_small_divisor_through5499)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- Exact small divisors of the normalized eleven seed leave 27 values
in the eleven-exponent interval from 9000 through 10999. -/
theorem core45_eleven_exponent_cases_between_9000_11000 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 9000 ≤ n.factorization 11) (heHi : n.factorization 11 < 11000) :
    n.factorization 11 ∈ ([9274, 9278, 9314, 9446, 9502, 9574, 9662, 10018, 10042,
      10118, 10154, 10162, 10198, 10306, 10342, 10358, 10418, 10454,
      10466, 10558, 10594, 10606, 10618, 10666, 10786, 10798, 10862] : List ℕ) := by
  let e := n.factorization 11
  change 9000 ≤ e at heLo
  change e < 11000 at heHi
  change e % 4 = 2 at he4
  change e ∈ ([9274, 9278, 9314, 9446, 9502, 9574, 9662, 10018, 10042,
      10118, 10154, 10162, 10198, 10306, 10342, 10358, 10418, 10454,
      10466, 10558, 10594, 10606, 10618, 10666, 10786, 10798, 10862] : List ℕ)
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
  by_cases hCut9400 : e < 9400
  · rcases eleven_half_has_small_divisor_through4699
        (by omega : 4500 ≤ e / 2) (by omega : e / 2 < 4700) hPrime with
      hCases | ⟨d, hd, hSmall, hDvd⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
      omega
    · exact (hExcluded hd hSmall hDvd).elim
  · by_cases hCut9800 : e < 9800
    · rcases eleven_half_has_small_divisor_through4899
          (by omega : 4700 ≤ e / 2) (by omega : e / 2 < 4900) hPrime with
        hCases | ⟨d, hd, hSmall, hDvd⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
        omega
      · exact (hExcluded hd hSmall hDvd).elim
    · by_cases hCut10200 : e < 10200
      · rcases eleven_half_has_small_divisor_through5099
            (by omega : 4900 ≤ e / 2) (by omega : e / 2 < 5100) hPrime with
          hCases | ⟨d, hd, hSmall, hDvd⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
          omega
        · exact (hExcluded hd hSmall hDvd).elim
      · by_cases hCut10600 : e < 10600
        · rcases eleven_half_has_small_divisor_through5299
              (by omega : 5100 ≤ e / 2) (by omega : e / 2 < 5300) hPrime with
            hCases | ⟨d, hd, hSmall, hDvd⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
            omega
          · exact (hExcluded hd hSmall hDvd).elim
        · rcases eleven_half_has_small_divisor_through5499
              (by omega : 5300 ≤ e / 2) (by omega : e / 2 < 5500) hPrime with
            hCases | ⟨d, hd, hSmall, hDvd⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
            omega
          · exact (hExcluded hd hSmall hDvd).elim

#print axioms core45_eleven_exponent_cases_between_9000_11000

end OMA.Erdos1052Z11ElevenCasesBetween9000And11000
