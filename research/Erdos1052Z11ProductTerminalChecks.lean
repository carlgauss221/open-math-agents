import Erdos1052Z11DividedLatticeChecks2974
import Erdos1052Z11DividedLatticeDataEarly

/-! Valuation bands for the exact terminal product test. -/

namespace OMA.Erdos1052Z11ProductTerminalChecks

open OMA.Erdos1052Z11DividedLatticeDataEarly
open OMA.Erdos1052Z11DividedLatticeChecks2974 (checkTerminalCover2974)
open OMA.Erdos1052Z11HighElevenSeedSuccessorEarly (earlyLargeElevenWeightFloor)

structure ProductTerminalBand where
  first : ℕ
  last : ℕ

structure ProductTerminalWeightRow where
  weight : ℕ
  smallElevenCap : ℕ
  terminalElevenCap : ℕ
  bands : List ProductTerminalBand

def productTerminalBandCheck (e k j w smallCap : ℕ) (band : ProductTerminalBand) : Bool :=
  let D : ℕ := 11 ^ band.first
  let V := earlyTerminalCorrectionProductCap e w
  let H := earlyTerminalDividedQuotient e w band.first
  let C := V / D ^ 2
  let M : ℕ := 11 ^ earlyLargeElevenWeightFloor e k j smallCap band.last
  decide (V / D < earlyTerminalCorrectionResidue e w band.first ∨
    (2 ≤ M ∧ (H + C < M - 1 ∨ C + (H + C) / (M - 1) < (M - H % M) % M)))

/-- Check the two weight caps and contiguous coverage by terminal product bands. -/
def checkProductTerminalRow (e k j : ℕ) (row : ProductTerminalWeightRow) : Bool :=
  decide (earlyTerminalOddPartCap e row.weight < 11 ^ (row.terminalElevenCap + 1) ∧
    2 ^ 14 * 10 ^ 503 < 2 ^ (4930 - row.weight) * 11 ^ (row.smallElevenCap + 1)) &&
    checkTerminalCover2974 ProductTerminalBand.first ProductTerminalBand.last
      (productTerminalBandCheck e k j row.weight row.smallElevenCap)
      (row.terminalElevenCap + 1) 0 row.bands

end OMA.Erdos1052Z11ProductTerminalChecks
