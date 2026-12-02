import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarEighteenElevenHalfCases
import Erdos1052Z11ElevenHalfDivisorChecksThrough5699
import Erdos1052Z11ElevenHalfDivisorChecksThrough5899
import Erdos1052Z11ElevenHalfDivisorChecksThrough6099
import Erdos1052Z11ElevenHalfDivisorChecksThrough6299
import Erdos1052Z11ElevenHalfDivisorChecksThrough6539

namespace OMA.Erdos1052Z11ElevenCasesBetween11000And13080

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5699 (eleven_half_has_small_divisor_through5699)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5899 (eleven_half_has_small_divisor_through5899)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough6099 (eleven_half_has_small_divisor_through6099)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough6299 (eleven_half_has_small_divisor_through6299)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough6539 (eleven_half_has_small_divisor_through6539)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- Exact small divisors of the normalized eleven seed leave 37 values
in the eleven-exponent interval from 11000 through 13079. -/
theorem core45_eleven_exponent_cases_between_11000_13080 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 11000 ≤ n.factorization 11) (heHi : n.factorization 11 < 13080) :
    n.factorization 11 ∈ ([11038, 11042, 11278, 11282, 11302, 11314, 11402, 11422, 11474,
      11602, 11614, 11642, 11678, 11702, 11714, 11734, 11806, 12058,
      12086, 12134, 12146, 12182, 12266, 12326, 12346, 12398, 12406,
      12526, 12542, 12574, 12602, 12622, 12674, 12778, 12962, 12982,
      13058] : List ℕ) := by
  let e := n.factorization 11
  change 11000 ≤ e at heLo
  change e < 13080 at heHi
  change e % 4 = 2 at he4
  change e ∈ ([11038, 11042, 11278, 11282, 11302, 11314, 11402, 11422, 11474,
      11602, 11614, 11642, 11678, 11702, 11714, 11734, 11806, 12058,
      12086, 12134, 12146, 12182, 12266, 12326, 12346, 12398, 12406,
      12526, 12542, 12574, 12602, 12622, 12674, 12778, 12962, 12982,
      13058] : List ℕ)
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
  by_cases hCut11400 : e < 11400
  · rcases eleven_half_has_small_divisor_through5699
        (by omega : 5500 ≤ e / 2) (by omega : e / 2 < 5700) hPrime with
      hCases | ⟨d, hd, hSmall, hDvd⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
      omega
    · exact (hExcluded hd hSmall hDvd).elim
  · by_cases hCut11800 : e < 11800
    · rcases eleven_half_has_small_divisor_through5899
          (by omega : 5700 ≤ e / 2) (by omega : e / 2 < 5900) hPrime with
        hCases | ⟨d, hd, hSmall, hDvd⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
        omega
      · exact (hExcluded hd hSmall hDvd).elim
    · by_cases hCut12200 : e < 12200
      · rcases eleven_half_has_small_divisor_through6099
            (by omega : 5900 ≤ e / 2) (by omega : e / 2 < 6100) hPrime with
          hCases | ⟨d, hd, hSmall, hDvd⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
          omega
        · exact (hExcluded hd hSmall hDvd).elim
      · by_cases hCut12600 : e < 12600
        · rcases eleven_half_has_small_divisor_through6299
              (by omega : 6100 ≤ e / 2) (by omega : e / 2 < 6300) hPrime with
            hCases | ⟨d, hd, hSmall, hDvd⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
            omega
          · exact (hExcluded hd hSmall hDvd).elim
        · rcases eleven_half_has_small_divisor_through6539
              (by omega : 6300 ≤ e / 2) (by omega : e / 2 < 6540) hPrime with
            hCases | ⟨d, hd, hSmall, hDvd⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
            omega
          · exact (hExcluded hd hSmall hDvd).elim

#print axioms core45_eleven_exponent_cases_between_11000_13080

end OMA.Erdos1052Z11ElevenCasesBetween11000And13080
