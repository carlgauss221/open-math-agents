import Erdos1052Z11ExteriorCore45Certificates
import Erdos1052Z11FinitePureTailAtLargeFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RefinedCore45Caps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pureTailBound)
open private W B from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

/-- A lower bound on the first extra prime and the corresponding cutoff for the second. -/
def bands : Finset (ℕ × ℕ) :=
  {(58922351164924629223, 1700000000000000000000),
    (69000000000000000000, 1600000000000000000000),
    (100000000000000000000, 1400000000000000000000),
    (333000000000000000000, 1149339649797187947662)}

theorem first_cap {b : ℕ} (hb : b ∈ partners) :
    seedRatio 382 78 * (∏ r ∈ coreWith2179742219647188991 b, W r) *
      (B 1149339649797187947662 ^ 17 * pureTailBound 1149339649797187947662) < 2 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

theorem second_cap {b lo L : ℕ} (hb : b ∈ partners) (hBand : (lo, L) ∈ bands) :
    seedRatio 382 78 * (∏ r ∈ coreWith2179742219647188991 b, W r) * W lo *
      (B L ^ 18 * pureTailBound L) < 2 := by
  have check : ∀ b ∈ partners, ∀ band ∈ bands,
      seedRatio 382 78 * (∏ r ∈ coreWith2179742219647188991 b, W r) * W band.1 *
        (B band.2 ^ 18 * pureTailBound band.2) < 2 := by
    decide +kernel
  exact check b hb (lo, L) hBand

end OMA.Erdos1052Z11RefinedCore45Caps
