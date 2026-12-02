import Erdos1052Z11DividedLatticeChecksEarly

/-! Terminal lattice checks with the cofactor cap from the large eleven successor. -/

namespace OMA.Erdos1052Z11RefinedCofactorLatticeChecks

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly
open OMA.Erdos1052Z11DividedLatticeChecks2974 (checkTerminalCover2974)
open OMA.Erdos1052Z11DividedLatticeChecksEarly
  (checkEarlyDividedTerminalBand earlyDividedTerminalCoefficient)
open OMA.Erdos1052Z11HighElevenSeedSuccessorEarly (earlyLargeElevenWeightFloor)

/-- The large eleven successor bounds the divided odd part times the small eleven seed product. -/
def refinedCofactorCap (e w lo high : ℕ) : ℕ :=
  earlyTerminalSeedQuotient e w / (11 ^ lo * (11 ^ high - 1))

/-- Both the odd-part cap and the cofactor cap constrain the divided odd part. -/
def refinedIntervalCap (e w lo high : ℕ) : ℕ :=
  min (earlyTerminalOddPartCap e w / 11 ^ lo) (refinedCofactorCap e w lo high)

def refinedIntervalShiftCap (j correctionCap cofactorCap : ℕ) (row : DividedTerminalInterval2974) : ℕ :=
  max (max 1 (correctionCap / row.first))
    (if j = 0 then 0 else min (smallElevenSeedProductCap2974 j * row.last) cofactorCap)

def checkRefinedCofactorInterval (j A : ℕ) (B : ℤ) (H M productCap correctionCap cofactorCap : ℕ)
    (row : DividedTerminalInterval2974) : Bool :=
  let l := row.multiplier
  let a := centeredTerminalResidue2974 ((l : ℤ) * A) M
  let b := centeredTerminalResidue2974 ((l : ℤ) * B) M
  let shift := refinedIntervalShiftCap j correctionCap cofactorCap row
  let bound := l * shift + a.natAbs * productCap + b.natAbs * row.last
  let target := l * H % M
  decide (0 < l ∧ bound < target ∧ bound < M - target)

def checkRefinedCofactorBand (e k j w smallCap : ℕ) (band : DividedTerminalBand2974) : Bool :=
  match band.intervals with
  | none => checkEarlyDividedTerminalBand e k j w smallCap band
  | some rows =>
    let high := earlyLargeElevenWeightFloor e k j smallCap band.last
    let D : ℕ := 11 ^ band.first
    let M : ℕ := 11 ^ (high - band.first)
    let H := earlyTerminalDividedQuotient e w band.first
    let V := earlyTerminalCorrectionProductCap e w
    let C := V / D ^ 2
    let Z := refinedCofactorCap e w band.first high
    decide (band.first ≤ high ∧ 0 < high ∧ C < (M - H % M) % M) &&
      checkTerminalCover2974 DividedTerminalInterval2974.first DividedTerminalInterval2974.last
        (checkRefinedCofactorInterval j (2 ^ w) (earlyDividedTerminalCoefficient e j w)
          H M (V / D) C Z) (refinedIntervalCap e w band.first high + 1) 1 rows

/-- Verify the valuation caps and all bands of a refined terminal row. -/
def checkRefinedCofactorLatticeRow (e k j : ℕ) (row : DividedTerminalWeightRow2974) : Bool :=
  decide (earlyTerminalOddPartCap e row.weight < 11 ^ (row.terminalElevenCap + 1) ∧
    2 ^ 14 * 10 ^ 503 < 2 ^ (4930 - row.weight) * 11 ^ (row.smallElevenCap + 1)) &&
    checkTerminalCover2974 DividedTerminalBand2974.first DividedTerminalBand2974.last
      (checkRefinedCofactorBand e k j row.weight row.smallElevenCap) (row.terminalElevenCap + 1)
      0 row.bands

end OMA.Erdos1052Z11RefinedCofactorLatticeChecks
