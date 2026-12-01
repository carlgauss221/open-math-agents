import Erdos1052Z11FarShortElevenOrderRows
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11FarShortElevenSeedShapes

def farShortBaseMultiplierCheck (M : ℕ) : Bool :=
  if 2 * M ≤ 10 ^ 34 + 1 then farShortElevenMultiplierCheck 32 M else true

def farShortEarlierBlockCheck (b : ℕ) (block : List ℕ) : Bool :=
  block.all fun d =>
    (farShortSingleFreeMultipliers b).all fun f => farShortBaseMultiplierCheck (d * f)

end OMA.Erdos1052Z11FarShortElevenSeedShapes
