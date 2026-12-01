import Erdos1052Z11FarUpperMiddleElevenShapeCheck
import Erdos1052Z11FarShortElevenSeedShapeData
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11FarUpperMiddleElevenBaseChecks

open OMA.Erdos1052Z11FarUpperMiddleElevenShapeCheck (upperMiddleElevenMultiplierCheck)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (farShortSingleFreeMultipliers)

def upperMiddleElevenBaseMultiplierCheck (M : ℕ) : Bool :=
  if 2 * M ≤ 10 ^ 34 + 1 then upperMiddleElevenMultiplierCheck 32 M else true

def upperMiddleElevenEarlierBlockCheck (b : ℕ) (block : List ℕ) : Bool :=
  block.all fun d =>
    (farShortSingleFreeMultipliers b).all fun f => upperMiddleElevenBaseMultiplierCheck (d * f)

end OMA.Erdos1052Z11FarUpperMiddleElevenBaseChecks
