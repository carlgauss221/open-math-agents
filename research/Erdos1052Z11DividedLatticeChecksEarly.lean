import Erdos1052Z11DividedLatticeChecks2974
import Erdos1052Z11DividedLatticeDataEarly

/-! Boolean checks for the divided terminal lattice at the early eleven exponents. -/

namespace OMA.Erdos1052Z11DividedLatticeChecksEarly

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly
open OMA.Erdos1052Z11DividedLatticeChecks2974
  (checkTerminalCover2974 checkDividedTerminalInterval2974)
open OMA.Erdos1052Z11HighElevenSeedSuccessorEarly (earlyLargeElevenWeightFloor)

def earlyDividedTerminalCoefficient (e j w : ℕ) : ℤ :=
  (if j = 0 then 1 else 0) - (earlyTerminalSeedRemainder e w : ℤ)

def checkEarlyDividedTerminalBand (e k j w smallCap : ℕ) (band : DividedTerminalBand2974) : Bool :=
  let high := earlyLargeElevenWeightFloor e k j smallCap band.last
  let D : ℕ := 11 ^ band.first
  let Q := earlyTerminalOddPartCap e w
  let V := earlyTerminalCorrectionProductCap e w
  decide (band.first ≤ high) &&
    match band.intervals with
    | none => decide (V / D < earlyTerminalCorrectionResidue e w band.first ∨
        earlyTerminalSeedQuotient e w + max V 1 < 11 ^ high)
    | some rows =>
      let M : ℕ := 11 ^ (high - band.first)
      let H := earlyTerminalDividedQuotient e w band.first
      let correctionCap := V / D ^ 2
      decide (correctionCap < (M - H % M) % M) &&
        checkTerminalCover2974 DividedTerminalInterval2974.first DividedTerminalInterval2974.last
          (checkDividedTerminalInterval2974 j (2 ^ w) (earlyDividedTerminalCoefficient e j w)
            H M (V / D) correctionCap) (Q / D + 1) 1 rows

/-- Verify both weight caps and the valuation bands of a terminal row. -/
def checkEarlyDividedTerminalRow (e k j : ℕ) (row : DividedTerminalWeightRow2974) : Bool :=
  decide (earlyTerminalOddPartCap e row.weight < 11 ^ (row.terminalElevenCap + 1) ∧
    2 ^ 14 * 10 ^ 503 < 2 ^ (4930 - row.weight) * 11 ^ (row.smallElevenCap + 1)) &&
    checkTerminalCover2974 DividedTerminalBand2974.first DividedTerminalBand2974.last
      (checkEarlyDividedTerminalBand e k j row.weight row.smallElevenCap) (row.terminalElevenCap + 1)
      0 row.bands

end OMA.Erdos1052Z11DividedLatticeChecksEarly
