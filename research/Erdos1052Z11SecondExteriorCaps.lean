import Erdos1052Z11LeastPrimeCandidatesAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SecondExteriorCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11LeastPrimeCandidatesAfterCore45 (leastPrimeCandidates)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open private W B from Erdos1052Z11Without240283

set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option exponentiation.threshold 512

theorem first_ge {b p : ℕ} (hb : b ∈ partners) (hp : p ∈ leastPrimeCandidates b) :
    25364273089539473407 ≤ p := by
  have hCheck : ∀ b ∈ partners, ∀ p ∈ leastPrimeCandidates b,
      25364273089539473407 ≤ p := by decide +kernel
  exact hCheck b hb p hp

theorem far_first_ge {b p : ℕ} (hb : b ∈ partners) (hp : p ∈ leastPrimeCandidates b)
    (hFar : p ∉ closePrimes) : 58922351164924629223 ≤ p := by
  have hCheck : ∀ b ∈ partners, ∀ p ∈ leastPrimeCandidates b,
      p ∉ closePrimes → 58922351164924629223 ≤ p := by decide +kernel
  exact hCheck b hb p hp hFar

theorem any_delta_lt : tailDelta 23000000000000000000000 22 < 1 := by
  decide +kernel

theorem far_delta_lt : tailDelta 6700000000000000000000 21 < 1 := by
  decide +kernel

/-- The upper abundance estimate at the second-prime cutoff for any first exterior prime. -/
theorem any_first_cap {b : ℕ} (hb : b ∈ partners) :
    seedRatio 382 78 * (∏ p ∈ coreWith2179742219647188991 b, W p) *
      W 25364273089539473407 *
      (B 23000000000000000000000 ^ 18 * (1 / (1 - tailDelta 23000000000000000000000 22))) < 2 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

/-- The smaller second-prime cutoff when the first exterior prime is in the far window. -/
theorem far_first_cap {b : ℕ} (hb : b ∈ partners) :
    seedRatio 382 78 * (∏ p ∈ coreWith2179742219647188991 b, W p) *
      W 58922351164924629223 *
      (B 6700000000000000000000 ^ 18 * (1 / (1 - tailDelta 6700000000000000000000 21))) < 2 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

end OMA.Erdos1052Z11SecondExteriorCaps
