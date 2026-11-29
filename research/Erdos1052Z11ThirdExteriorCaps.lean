import Erdos1052Z11SecondCoreSieve
import Erdos1052Z11FinitePureTailAtLargeFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThirdExteriorCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pureTailBound)
open private W B from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

/-- A lower bound on the second exterior prime and the associated cutoff for the third. -/
def thirdBands : Finset (ℕ × ℕ) :=
  {(62331255119565671263, 4000000000000000000000),
    (100000000000000000000, 2800000000000000000000),
    (200000000000000000000, 2300000000000000000000),
    (300000000000000000000, 2000000000000000000000)}

theorem third_cap {b qFloor L : ℕ} (hb : b ∈ partners)
    (hBand : (qFloor, L) ∈ thirdBands) :
    seedRatio 382 78 * (∏ r ∈ coreWith2179742219647188991 b, W r) *
      W 58922351164924629223 * W qFloor * (B L ^ 19 * pureTailBound L) < 2 := by
  have checked : ∀ b ∈ partners, ∀ band ∈ thirdBands,
      seedRatio 382 78 * (∏ r ∈ coreWith2179742219647188991 b, W r) *
        W 58922351164924629223 * W band.1 * (B band.2 ^ 19 * pureTailBound band.2) < 2 := by
    decide +kernel
  exact checked b hb (qFloor, L) hBand

theorem second_data {b q : ℕ} (hb : b ∈ partners) (hqList : q ∈ secondCandidates b)
    (hqHi : q < 900000000000000000000) :
    62331255119565671263 ≤ q ∧ q ∈ farCandidates b := by
  have checked : ∀ b ∈ partners, ∀ q ∈ secondCandidates b,
      q < 900000000000000000000 → 62331255119565671263 ≤ q ∧ q ∈ farCandidates b := by
    decide +kernel
  exact checked b hb q hqList hqHi

end OMA.Erdos1052Z11ThirdExteriorCaps
