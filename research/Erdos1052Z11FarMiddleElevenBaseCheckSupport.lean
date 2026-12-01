import Erdos1052Z11FarMiddleElevenShapeCheck
import Erdos1052Z11FarShortElevenSeedShapeData
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11FarMiddleElevenBaseChecks

open OMA.Erdos1052Z11FarMiddleElevenShapeCheck (middleElevenMultiplierCheck)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (farShortSingleFreeMultipliers)

def middleElevenBaseMultiplierCheck (M : ℕ) : Bool :=
  if 2 * M ≤ 10 ^ 34 + 1 then middleElevenMultiplierCheck 32 M else true

def middleElevenEarlierBlockCheck (b : ℕ) (block : List ℕ) : Bool :=
  block.all fun d =>
    (farShortSingleFreeMultipliers b).all fun f => middleElevenBaseMultiplierCheck (d * f)

end OMA.Erdos1052Z11FarMiddleElevenBaseChecks
