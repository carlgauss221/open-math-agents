import Erdos1052Z11SecondCoreSieve
import Erdos1052Z11PureTailAt600Quintillion
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WeightedCore45Caps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11PureTailAt600Quintillion (pureTailBound)
open private free from Erdos1052Z11Core45FarSieveData
open private W B from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

/-- The smallest candidate at the new floor for which `r` is the largest free
divisor of the successor, capped at the upper limit. -/
def rootFloor (b r : ℕ) : ℕ :=
  (insert 6700000000000000000000 ((secondCandidates b).filter (fun p =>
    600000000000000000000 ≤ p ∧ r ∣ p + 1 ∧
      ∀ s ∈ free b, s ∣ p + 1 → s ≤ r))).min' (by simp)

theorem floor_bounds {b : ℕ} (hb : b ∈ partners) (r : ℕ) (hr : r ∈ free b) :
    2 ≤ rootFloor b r ∧ rootFloor b r ≤ 6700000000000000000000 := by
  have checked : ∀ b ∈ partners, ∀ r ∈ free b,
      2 ≤ rootFloor b r ∧ rootFloor b r ≤ 6700000000000000000000 := by
    decide +kernel
  exact checked b hb r hr

theorem root_floor_cover {b p : ℕ} (hb : b ∈ partners) (hp : p ∈ secondCandidates b)
    (hpLo : 600000000000000000000 ≤ p) (hHasFactor : ∃ r ∈ free b, r ∣ p + 1) :
    ∃ r ∈ free b, r ∣ p + 1 ∧ rootFloor b r ≤ p := by
  have checked : ∀ b ∈ partners, ∀ p ∈ secondCandidates b,
      600000000000000000000 ≤ p → (∃ r ∈ free b, r ∣ p + 1) →
        ∃ r ∈ free b, r ∣ p + 1 ∧ rootFloor b r ≤ p := by
    decide +kernel
  exact checked b hb p hp hpLo hHasFactor

theorem weighted_cap {b : ℕ} (hb : b ∈ partners) :
    seedRatio 382 78 * (∏ r ∈ coreWith2179742219647188991 b, W r) *
      ((∏ r ∈ free b, B (rootFloor b r)) * pureTailBound) < 2 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

end OMA.Erdos1052Z11WeightedCore45Caps
