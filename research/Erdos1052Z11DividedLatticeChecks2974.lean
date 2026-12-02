import Erdos1052Z11DividedLatticeData2974

/-! Boolean checks for the divided terminal lattice certificates at exponent 2974. -/

namespace OMA.Erdos1052Z11DividedLatticeChecks2974

open OMA.Erdos1052Z11DividedLatticeData2974

/-- Check contiguous coverage from `next` up to `stop`, excluding `stop`. -/
def checkTerminalCover2974 {α : Type} (first last : α → ℕ) (check : α → Bool)
    (stop : ℕ) : ℕ → List α → Bool
  | next, [] => decide (next = stop)
  | next, row :: rows =>
    decide (first row = next ∧ first row ≤ last row) && check row &&
      checkTerminalCover2974 first last check stop (last row + 1) rows

def dividedTerminalCoefficient2974 (j w : ℕ) : ℤ :=
  (if j = 0 then 1 else 0) - (terminalSeedRemainder2974 w : ℤ)

def dividedTerminalShiftCap2974 (j correctionCap : ℕ) (row : DividedTerminalInterval2974) : ℕ :=
  max (max 1 (correctionCap / row.first))
    (if j = 0 then 0 else smallElevenSeedProductCap2974 j * row.last)

def checkDividedTerminalInterval2974 (j A : ℕ) (B : ℤ) (H M productCap correctionCap : ℕ)
    (row : DividedTerminalInterval2974) : Bool :=
  let l := row.multiplier
  let a := centeredTerminalResidue2974 ((l : ℤ) * A) M
  let b := centeredTerminalResidue2974 ((l : ℤ) * B) M
  let shift := dividedTerminalShiftCap2974 j correctionCap row
  let bound := l * shift + a.natAbs * productCap + b.natAbs * row.last
  let target := l * H % M
  decide (0 < l ∧ bound < target ∧ bound < M - target)

def checkDividedTerminalBand2974 (k j w smallCap : ℕ) (band : DividedTerminalBand2974) : Bool :=
  let high := largeElevenWeightFloor2974 k j smallCap band.last
  let D : ℕ := 11 ^ band.first
  let Q := terminalOddPartCap2974 w
  let V := terminalCorrectionProductCap2974 w
  decide (band.first ≤ high) &&
    match band.intervals with
    | none => decide (V / D < terminalCorrectionResidue2974 w band.first)
    | some rows =>
      let M : ℕ := 11 ^ (high - band.first)
      let H := terminalDividedQuotient2974 w band.first
      let correctionCap := V / D ^ 2
      decide (correctionCap < (M - H % M) % M) &&
        checkTerminalCover2974 DividedTerminalInterval2974.first DividedTerminalInterval2974.last
          (checkDividedTerminalInterval2974 j (2 ^ w) (dividedTerminalCoefficient2974 j w)
            H M (V / D) correctionCap) (Q / D + 1) 1 rows

/-- Verify the weight caps and every valuation band of a terminal row. -/
def checkDividedTerminalRow2974 (k j : ℕ) (row : DividedTerminalWeightRow2974) : Bool :=
  decide (terminalOddPartCap2974 row.weight < 11 ^ (row.terminalElevenCap + 1) ∧
    2 ^ 14 * 10 ^ 503 < 2 ^ (4930 - row.weight) * 11 ^ (row.smallElevenCap + 1)) &&
    checkTerminalCover2974 DividedTerminalBand2974.first DividedTerminalBand2974.last
      (checkDividedTerminalBand2974 k j row.weight row.smallElevenCap) (row.terminalElevenCap + 1)
      0 row.bands

end OMA.Erdos1052Z11DividedLatticeChecks2974
