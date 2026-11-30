import Erdos1052Z11NearSecondData
import Erdos1052Z11NearMinimumCandidateData
import Erdos1052Z11PureSuccessorTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSecondChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open private B from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 512

/-- The proposed second minimum cutoff has a convergent pure tail and a
strict abundance bound for all first minimum candidates. -/
theorem near_second_checks {b c p : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hpList : p ∈ nearMinimumCandidates b c) :
    let L := closeSecondLimit b c p
    let R := extendProducts (nearProducts b c) p
    3 ≤ L ∧ L ≤ 531 * 10 ^ 21 ∧ tailDelta L 25 < 1 ∧
      seedRatio 414 78 * ((R.1 : ℚ) / R.2) * (B L ^ 16 * (1 / (1 - tailDelta L 25))) < 2 := by
  have hChecks : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ p ∈ nearMinimumCandidates b c,
      let L := closeSecondLimit b c p
      let R := extendProducts (nearProducts b c) p
      3 ≤ L ∧ L ≤ 531 * 10 ^ 21 ∧ tailDelta L 25 < 1 ∧
        seedRatio 414 78 * ((R.1 : ℚ) / R.2) * (B L ^ 16 * (1 / (1 - tailDelta L 25))) < 2 := by
    decide +kernel
  exact hChecks b hb c hc p hpList

end OMA.Erdos1052Z11NearSecondChecks
