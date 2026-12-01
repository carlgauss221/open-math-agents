import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearBinaryLinkDelta
open OMA.Erdos1052Z11NearFourPairLinkChecks
  (NearLinkParts NearLinkRow nearLinkRows nearLinkFloor nearLinkLowCap)

def binaryLinkDeltaOddPartCap : Nat := nearLinkLowCap / 2 ^ 30

def binaryLinkDeltaRows (b : Nat) : List NearLinkRow := (nearLinkRows b).take 2

/-- Check the predecessor weights from thirty through forty-nine. -/
def binaryLinkDeltaCheck (b d : Nat) : Bool :=
  (List.range' 30 (min 50 ((nearLinkLowCap / d).log2 + 1) - 30)).all fun a =>
    let r := 2 ^ a * d - 1
    if nearLinkFloor ≤ r then (binaryLinkDeltaRows b).all (fun row => row.checkPredecessor r)
    else true

/-- A search below the cap never enters a right branch whose pivot exceeds it. -/
def boundedLinkPartsCheck (cap : Nat) (test : Nat → Bool) : NearLinkParts → Bool
  | .leaf values => values.all fun d => if d ≤ cap then test d else true
  | .branch pivot left right =>
      boundedLinkPartsCheck cap test left &&
        (if cap < pivot then true else boundedLinkPartsCheck cap test right)

def binaryLinkDeltaPartsCheck (b : Nat) : NearLinkParts → Bool :=
  boundedLinkPartsCheck binaryLinkDeltaOddPartCap (binaryLinkDeltaCheck b)

end OMA.Erdos1052Z11NearBinaryLinkDelta
