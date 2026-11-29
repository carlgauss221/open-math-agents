import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11ExteriorSeedBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarExteriorCardinalityCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

/-- Each pair records a lower bound for the remaining primes and a count to exclude. -/
def countBands : Finset (ℕ × ℕ) :=
  {(58922351164924629223, 1), (100000000000000000000, 3), (200000000000000000000, 6),
    (300000000000000000000, 9), (400000000000000000000, 12), (500000000000000000000, 15),
    (600000000000000000000, 19), (700000000000000000000, 22), (800000000000000000000, 25)}

/-- The abundance cap is strict in every count band for either partner. -/
theorem count_cap {b qFloor k : ℕ} (hb : b ∈ partners) (hBand : (qFloor, k) ∈ countBands) :
    seedRatio 382 78 * (∏ r ∈ coreWith2179742219647188991 b, W r) *
      W 58922351164924629223 * W qFloor ^ k < 2 := by
  have checked : ∀ b ∈ partners, ∀ band ∈ countBands,
      seedRatio 382 78 * (∏ r ∈ coreWith2179742219647188991 b, W r) *
        W 58922351164924629223 * W band.1 ^ band.2 < 2 := by
    decide +kernel
  exact checked b hb (qFloor, k) hBand

end OMA.Erdos1052Z11FarExteriorCardinalityCaps
