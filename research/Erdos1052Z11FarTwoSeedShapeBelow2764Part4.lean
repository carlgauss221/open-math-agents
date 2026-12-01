import Erdos1052Z11FarTwoSeedShapeBelow2764Base

namespace OMA.Erdos1052Z11FarTwoSeedShapeBelow2764

open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorLeftFactors twoExteriorProducts)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedProductListCheck)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16000

private def lefts : List ℕ := ((((twoExteriorLeftFactors.drop 4).drop 5).drop 6).take 7)

private theorem checked_block_1 :
    seedProductListCheck (twoExteriorProducts (lefts.take 2)) = true := by
  decide +kernel

private theorem checked_block_2 :
    seedProductListCheck (twoExteriorProducts ((lefts.drop 2).take 2)) = true := by
  decide +kernel

private theorem checked_block_3 :
    seedProductListCheck (twoExteriorProducts (((lefts.drop 2).drop 2).take 3)) = true := by
  decide +kernel

theorem checked_part_4 :
    seedProductListCheck (twoExteriorProducts ((((twoExteriorLeftFactors.drop 4).drop 5).drop 6).take 7)) = true :=
  check_take_drop (lefts := lefts) (n := 2) checked_block_1
    (check_take_drop (lefts := (lefts.drop 2)) (n := 2) checked_block_2
      (checked_block_3))

end OMA.Erdos1052Z11FarTwoSeedShapeBelow2764
