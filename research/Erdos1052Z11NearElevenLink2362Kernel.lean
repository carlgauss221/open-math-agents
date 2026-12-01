import Erdos1052Z11NearBinaryLinkDeltaKernel

namespace OMA.Erdos1052Z11NearElevenLink2362

open OMA.Erdos1052Z11NearBinaryLinkDelta (boundedLinkPartsCheck)
open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkParts nearLinkCap nearLinkLowCap)

set_option exponentiation.threshold 6000

def nearEleven2362PartCap : Nat := nearLinkLowCap / 2 ^ 88

def nearEleven2362DestinationCheck (r c : Nat) : Bool :=
  let x := 2 * r * c - 1
  if (x - 1) % (4 * 1181) = 0 then decide ((1 + 11 ^ 2362) % x ≠ 0) else true

def nearEleven2362PredecessorCheck (parts : NearLinkParts) (d : Nat) : Bool :=
  (List.range' 88 ((nearLinkLowCap / d).log2 + 1 - 88)).all fun a =>
    let r := 2 ^ a * d - 1
    boundedLinkPartsCheck (nearLinkCap / (2 * r)) (nearEleven2362DestinationCheck r) parts

/-- Check both cofactors in the covered tree with the size bounds for a predecessor of weight at least 88. -/
def nearEleven2362TreeCheck (parts : NearLinkParts) : Bool :=
  boundedLinkPartsCheck nearEleven2362PartCap (nearEleven2362PredecessorCheck parts) parts

end OMA.Erdos1052Z11NearElevenLink2362
