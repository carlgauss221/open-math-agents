import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarEighteenElevenHalfCases
import Erdos1052Z11ElevenHalfDivisorChecksThrough1999

namespace OMA.Erdos1052Z11ElevenCasesBetween3800And4000

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough1999 (eleven_half_has_small_divisor_through1999)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- Exact small divisors of the normalized eleven seed leave three values
in the eleven-exponent interval from 3800 through 3999. -/
theorem core45_eleven_exponent_cases_between_3800_4000 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 3800 ≤ n.factorization 11) (heHi : n.factorization 11 < 4000) :
    n.factorization 11 ∈ ([3862, 3898, 3902] : List ℕ) := by
  let e := n.factorization 11
  change 3800 ≤ e at heLo
  change e < 4000 at heHi
  change e % 4 = 2 at he4
  change e ∈ ([3862, 3898, 3902] : List ℕ)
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
  rcases eleven_half_has_small_divisor_through1999 (by omega : 1900 ≤ e / 2)
      (by omega : e / 2 < 2000) hPrime with hCases | ⟨d, hd, hSmall, hDvd⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases ⊢
    omega
  · rw [hDouble] at hDvd
    exact ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd hSmall).2 hDvd).elim

#print axioms core45_eleven_exponent_cases_between_3800_4000

end OMA.Erdos1052Z11ElevenCasesBetween3800And4000
