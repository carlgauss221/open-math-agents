import Erdos1052Z11SingleExteriorGapData

namespace OMA.Erdos1052Z11NearExteriorGapData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts gapHolds)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

/-- Both near primes give strict adjacent-weight inequalities in either core. -/
theorem near_gap_check {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    gapHolds ((coreProducts b).1 * (c + 1)) ((coreProducts b).2 * c) := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      gapHolds ((coreProducts b).1 * (c + 1)) ((coreProducts b).2 * c) := by
    decide +kernel
  exact hCheck b hb c hc

/-- The successor product in each of the four enlarged cores is divisible by (2^{409}). -/
theorem near_core_twopow_dvd {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    2 ^ 409 ∣ ∏ p ∈ insert c (coreWith2179742219647188991 b), (p + 1) := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      2 ^ 409 ∣ ∏ p ∈ insert c (coreWith2179742219647188991 b), (p + 1) := by
    decide +kernel
  exact hCheck b hb c hc

theorem near_core_data {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    c ∉ coreWith2179742219647188991 b ∧ c ≠ 2 ∧ c ≠ 11 := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      c ∉ coreWith2179742219647188991 b ∧ c ≠ 2 ∧ c ≠ 11 := by
    decide +kernel
  exact hCheck b hb c hc

end OMA.Erdos1052Z11NearExteriorGapData
