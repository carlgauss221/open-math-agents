import Erdos1052Z11NearFourPairLinkMultipliers

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

def secondRCoreCandidates : List Nat := nearLinkRCoreParts 57541523968855453

def secondRAttachedParts (d : Nat) : List Nat :=
  (secondRCoreCandidates.filter (fun m => m ≤ nearLinkRCap / nearLinkEarlierFloor)).filterMap
    (fun m => if d * m ≤ nearLinkRCap then some (d * m) else none)

def secondRCheckPart : Nat → Bool := nearLinkCheckPowers nearLinkRCap 28 secondParts.contains

def secondRParentBlock (i : Nat) : List Nat :=
  (nearLinkEarlierValues.drop (246 * i)).take 246

def secondRBlockCheck (i : Nat) : Bool :=
  ((secondRParentBlock i).flatMap secondRAttachedParts).all secondRCheckPart

end OMA.Erdos1052Z11NearFourPairLinkChecks
