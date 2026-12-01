import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

/-- In a bounded product, at most one factor can come from the exterior prefix. -/
def nearLinkProducts (cap : Nat) (core : List Nat) : List Nat :=
  let small := core.filter (fun m => m ≤ cap / nearLinkEarlierFloor)
  core ++ nearLinkEarlierValues.flatMap fun d =>
    small.filterMap fun m => if d * m ≤ cap then some (d * m) else none

def nearLinkRCheck (b : Nat) : Bool :=
  (nearLinkProducts nearLinkRCap (nearLinkRCoreParts b)).all
    (nearLinkCheckPowers nearLinkRCap 28 (nearLinkParts b).contains)

def nearLinkXCheck (b : Nat) : Bool :=
  (nearLinkProducts nearLinkXCap (nearLinkXCoreParts b)).all
    (nearLinkCheckPowers nearLinkXCap 23 (fun c => (nearLinkRows b).all (·.coversMultiplier c)))

end OMA.Erdos1052Z11NearFourPairLinkChecks
