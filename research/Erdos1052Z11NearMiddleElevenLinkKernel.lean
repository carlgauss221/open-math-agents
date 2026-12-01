import Erdos1052Z11NearFourPairLinkKernel

namespace OMA.Erdos1052Z11NearMiddleElevenLinkChecks

open OMA.Erdos1052Z11NearFourPairLinkChecks (nearLinkFloor nearLinkCap)

structure MiddleSeedRow where
  index : Nat
  inverseSlots : Nat
  powerSlots : Nat
  seed : Nat

structure MiddleCoefficient where
  value : Nat
  inverse607 : Nat
  inverse647 : Nat

private def slotAt (bits width r : Nat) : Nat := (bits >>> (width * r)) % (2 ^ width)

def MiddleSeedRow.inverse (row : MiddleSeedRow) (d : Nat) : Nat :=
  slotAt row.inverseSlots 10 (d % row.index)

def MiddleSeedRow.powerTag (row : MiddleSeedRow) (d : Nat) : Nat :=
  slotAt row.powerSlots 8 (d % row.index)

def middleCoefficientCap (d : Nat) : Nat :=
  nearLinkCap / (2 * max nearLinkFloor (2 * d - 1))

/-- The order condition selects one possible exponent for this odd part and coefficient. -/
def middleCheckCell (row : MiddleSeedRow) (d inv c ci : Nat) : Bool :=
  let a := row.powerTag ((inv * (ci + 1)) % row.index)
  if a = 0 then true else
    let r := 2 ^ a * d - 1
    let x := 2 * r * c - 1
    if nearLinkFloor ≤ r ∧ x < nearLinkCap then decide (row.seed % x ≠ 0) else true

def middleCheckCoefficients (row607 row647 : MiddleSeedRow) (d inv607 inv647 bound : Nat) :
    List MiddleCoefficient → Bool
  | [] => true
  | coefficient :: coefficients =>
      let c := coefficient.value
      if c ≤ bound then
        middleCheckCell row607 d inv607 c coefficient.inverse607 &&
          middleCheckCell row647 d inv647 c coefficient.inverse647 &&
          middleCheckCoefficients row607 row647 d inv607 inv647 bound coefficients
      else true

def nearMiddleCheckOddPart (row607 row647 : MiddleSeedRow) (rows : List MiddleCoefficient) (d : Nat) : Bool :=
  let inv607 := row607.inverse d
  let inv647 := row647.inverse d
  decide ((d * inv607) % row607.index = 1) &&
    decide ((d * inv647) % row647.index = 1) &&
    middleCheckCoefficients row607 row647 d inv607 inv647 (middleCoefficientCap d) rows

end OMA.Erdos1052Z11NearMiddleElevenLinkChecks
