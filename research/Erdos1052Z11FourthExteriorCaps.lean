import Erdos1052Z11SecondCoreSieve
import Erdos1052Z11FinitePureTailAtLargeFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthExteriorCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pureTailBound)
open private W B from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

/-- Lower bounds on the second and third primes and the corresponding cutoff for the fourth. -/
def fourthBands : Finset (ℕ × ℕ × ℕ) :=
  {(62331255119565671263, 70243201813508792023, 200000000000000000000000),
    (100000000000000000000, 100000000000000000000, 6000000000000000000000),
    (150000000000000000000, 150000000000000000000, 3500000000000000000000),
    (200000000000000000000, 200000000000000000000, 3000000000000000000000),
    (300000000000000000000, 300000000000000000000, 2500000000000000000000),
    (62331255119565671263, 200000000000000000000, 6700000000000000000000),
    (62331255119565671263, 300000000000000000000, 5500000000000000000000)}

/-- Use the geometric tail directly at the uniform cutoff and the finite sieve at the smaller bands. -/
def fourthPureBound (L : ℕ) : ℚ :=
  if L = 200000000000000000000000 then 1 / (1 - tailDelta L 25) else pureTailBound L

theorem uniform_tail_lt_one : tailDelta 200000000000000000000000 25 < 1 := by
  decide +kernel

theorem fourth_cap {b qlo rlo L : ℕ} (hb : b ∈ partners)
    (hBand : (qlo, rlo, L) ∈ fourthBands) :
    seedRatio 382 78 * (∏ r ∈ coreWith2179742219647188991 b, W r) *
      W 58922351164924629223 * W qlo * W rlo * (B L ^ 20 * fourthPureBound L) < 2 := by
  have checked : ∀ b ∈ partners, ∀ band ∈ fourthBands,
      seedRatio 382 78 * (∏ r ∈ coreWith2179742219647188991 b, W r) *
        W 58922351164924629223 * W band.1 * W band.2.1 *
          (B band.2.2 ^ 20 * fourthPureBound band.2.2) < 2 := by
    decide +kernel
  exact checked b hb (qlo, rlo, L) hBand

theorem third_data {b r : ℕ} (hb : b ∈ partners) (hrList : r ∈ secondCandidates b)
    (hrHi : r < 4000000000000000000000) (hFloor : 62331255119565671263 < r) :
    r ∈ farCandidates b ∧ 70243201813508792023 ≤ r := by
  have checked : ∀ b ∈ partners, ∀ r ∈ secondCandidates b,
      r < 4000000000000000000000 → 62331255119565671263 < r →
        r ∈ farCandidates b ∧ 70243201813508792023 ≤ r := by
    decide +kernel
  exact checked b hb r hrList hrHi hFloor

end OMA.Erdos1052Z11FourthExteriorCaps
