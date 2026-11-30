import Erdos1052Z11NearMinimumData
import Erdos1052Z11PrimePureTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearMinimumPure

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11NearMinimumData (closeMinimumLimit)
open OMA.Erdos1052Z11PrimePureTail (primePureTailBound)
open private B from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

/-- The refined pure tail and fifteen non-pure paths give a strict abundance
bound for each enlarged core at the proposed minimum cutoff. -/
theorem near_minimum_cap {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    seedRatio 414 78 * (((nearProducts b c).1 : ℚ) / (nearProducts b c).2) *
      (B (closeMinimumLimit c) ^ 15 * primePureTailBound (closeMinimumLimit c)) < 2 := by
  have hChecks : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      seedRatio 414 78 * (((nearProducts b c).1 : ℚ) / (nearProducts b c).2) *
        (B (closeMinimumLimit c) ^ 15 * primePureTailBound (closeMinimumLimit c)) < 2 := by
    decide +kernel
  exact hChecks b hb c hc

end OMA.Erdos1052Z11NearMinimumPure
