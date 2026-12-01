import Erdos1052Z11FarTwoSeedShapeBelow2362Base

namespace OMA.Erdos1052Z11FarTwoSeedShapeBelow2362

open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorLeftFactors twoExteriorProducts)
open OMA.Erdos1052Z11SeedProductOrderBelow2362 (seedProductListCheck)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 12000

private def lefts : List ℕ := ((twoExteriorLeftFactors.drop 4).take 5)

private theorem checked_block_1 :
    seedProductListCheck (twoExteriorProducts (lefts.take 1)) = true := by
  decide +kernel

private theorem checked_block_2 :
    seedProductListCheck (twoExteriorProducts ((lefts.drop 1).take 1)) = true := by
  decide +kernel

private theorem checked_block_3 :
    seedProductListCheck (twoExteriorProducts (((lefts.drop 1).drop 1).take 1)) = true := by
  decide +kernel

private theorem checked_block_4 :
    seedProductListCheck (twoExteriorProducts ((((lefts.drop 1).drop 1).drop 1).take 2)) = true := by
  decide +kernel

theorem checked_part_2 :
    seedProductListCheck (twoExteriorProducts ((twoExteriorLeftFactors.drop 4).take 5)) = true :=
  check_take_drop (lefts := lefts) (n := 1) checked_block_1
    (check_take_drop (lefts := (lefts.drop 1)) (n := 1) checked_block_2
      (check_take_drop (lefts := ((lefts.drop 1).drop 1)) (n := 1) checked_block_3
        (checked_block_4)))

end OMA.Erdos1052Z11FarTwoSeedShapeBelow2362
