import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarEighteenElevenHalfCases
import Erdos1052Z11ElevenHalfDivisorChecksThrough3099
import Erdos1052Z11ElevenHalfDivisorChecksThrough3299
import Erdos1052Z11ElevenHalfDivisorChecksThrough3499

namespace OMA.Erdos1052Z11ElevenCasesBetween5800And7000

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3099 (eleven_half_has_small_divisor_through3099)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3299 (eleven_half_has_small_divisor_through3299)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3499 (eleven_half_has_small_divisor_through3499)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- Exact small divisors of the normalized eleven seed leave 14 values
in the eleven-exponent interval from 5800 through 6999. -/
theorem core45_eleven_exponent_cases_between_5800_7000 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 5800 ≤ n.factorization 11) (heHi : n.factorization 11 < 7000) :
    n.factorization 11 ∈ ([5834, 5878, 6098, 6122, 6338, 6382, 6506, 6658, 6662,
      6686, 6746, 6866, 6922, 6926] : List ℕ) := by
  let e := n.factorization 11
  change 5800 ≤ e at heLo
  change e < 7000 at heHi
  change e % 4 = 2 at he4
  change e ∈ ([5834, 5878, 6098, 6122, 6338, 6382, 6506, 6658, 6662,
      6686, 6746, 6866, 6922, 6926] : List ℕ)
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
  by_cases hCut6200 : e < 6200
  · rcases eleven_half_has_small_divisor_through3099
        (by omega : 2900 ≤ e / 2) (by omega : e / 2 < 3100) hPrime with
      hCases | ⟨d, hd, hSmall, hDvd⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
      omega
    · exact (hExcluded hd hSmall hDvd).elim
  · by_cases hCut6600 : e < 6600
    · rcases eleven_half_has_small_divisor_through3299
          (by omega : 3100 ≤ e / 2) (by omega : e / 2 < 3300) hPrime with
        hCases | ⟨d, hd, hSmall, hDvd⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
        omega
      · exact (hExcluded hd hSmall hDvd).elim
    · rcases eleven_half_has_small_divisor_through3499
          (by omega : 3300 ≤ e / 2) (by omega : e / 2 < 3500) hPrime with
        hCases | ⟨d, hd, hSmall, hDvd⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
        omega
      · exact (hExcluded hd hSmall hDvd).elim

#print axioms core45_eleven_exponent_cases_between_5800_7000

end OMA.Erdos1052Z11ElevenCasesBetween5800And7000
