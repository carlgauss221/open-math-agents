import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarEighteenElevenHalfCases
import Erdos1052Z11ElevenHalfDivisorChecksThrough3699
import Erdos1052Z11ElevenHalfDivisorChecksThrough3899
import Erdos1052Z11ElevenHalfDivisorChecksThrough4099
import Erdos1052Z11ElevenHalfDivisorChecksThrough4299
import Erdos1052Z11ElevenHalfDivisorChecksThrough4499

namespace OMA.Erdos1052Z11ElevenCasesBetween7000And9000

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3699 (eleven_half_has_small_divisor_through3699)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3899 (eleven_half_has_small_divisor_through3899)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4099 (eleven_half_has_small_divisor_through4099)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4299 (eleven_half_has_small_divisor_through4299)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4499 (eleven_half_has_small_divisor_through4499)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- Exact small divisors of the normalized eleven seed leave 26 values
in the eleven-exponent interval from 7000 through 8999. -/
theorem core45_eleven_exponent_cases_between_7000_9000 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 7000 ≤ n.factorization 11) (heHi : n.factorization 11 < 9000) :
    n.factorization 11 ∈ ([7034, 7142, 7186, 7342, 7346, 7838, 7846, 7862, 8186,
      8222, 8258, 8318, 8354, 8402, 8458, 8462, 8506, 8578,
      8654, 8678, 8714, 8726, 8782, 8842, 8902, 8966] : List ℕ) := by
  let e := n.factorization 11
  change 7000 ≤ e at heLo
  change e < 9000 at heHi
  change e % 4 = 2 at he4
  change e ∈ ([7034, 7142, 7186, 7342, 7346, 7838, 7846, 7862, 8186,
      8222, 8258, 8318, 8354, 8402, 8458, 8462, 8506, 8578,
      8654, 8678, 8714, 8726, 8782, 8842, 8902, 8966] : List ℕ)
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
  by_cases hCut7400 : e < 7400
  · rcases eleven_half_has_small_divisor_through3699
        (by omega : 3500 ≤ e / 2) (by omega : e / 2 < 3700) hPrime with
      hCases | ⟨d, hd, hSmall, hDvd⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
      omega
    · exact (hExcluded hd hSmall hDvd).elim
  · by_cases hCut7800 : e < 7800
    · rcases eleven_half_has_small_divisor_through3899
          (by omega : 3700 ≤ e / 2) (by omega : e / 2 < 3900) hPrime with
        hCases | ⟨d, hd, hSmall, hDvd⟩
      · simp only [List.not_mem_nil] at hCases
      · exact (hExcluded hd hSmall hDvd).elim
    · by_cases hCut8200 : e < 8200
      · rcases eleven_half_has_small_divisor_through4099
            (by omega : 3900 ≤ e / 2) (by omega : e / 2 < 4100) hPrime with
          hCases | ⟨d, hd, hSmall, hDvd⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
          omega
        · exact (hExcluded hd hSmall hDvd).elim
      · by_cases hCut8600 : e < 8600
        · rcases eleven_half_has_small_divisor_through4299
              (by omega : 4100 ≤ e / 2) (by omega : e / 2 < 4300) hPrime with
            hCases | ⟨d, hd, hSmall, hDvd⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
            omega
          · exact (hExcluded hd hSmall hDvd).elim
        · rcases eleven_half_has_small_divisor_through4499
              (by omega : 4300 ≤ e / 2) (by omega : e / 2 < 4500) hPrime with
            hCases | ⟨d, hd, hSmall, hDvd⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
            omega
          · exact (hExcluded hd hSmall hDvd).elim

#print axioms core45_eleven_exponent_cases_between_7000_9000

end OMA.Erdos1052Z11ElevenCasesBetween7000And9000
