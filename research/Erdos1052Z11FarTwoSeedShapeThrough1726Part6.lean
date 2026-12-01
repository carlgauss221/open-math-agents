import Erdos1052Z11FarTwoSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11FarTwoSeedShapeThrough1726

open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorLeftFactors twoExteriorProducts)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1726 (farSeedProductListCheck)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

private def lefts : List ℕ := (((((twoExteriorLeftFactors.drop 4).drop 5).drop 6).drop 7).drop 11)

private theorem checked_block_1 :
    farSeedProductListCheck (twoExteriorProducts (lefts.take 6)) = true := by
  decide +kernel

private theorem checked_block_2 :
    farSeedProductListCheck (twoExteriorProducts (lefts.drop 6)) = true := by
  decide +kernel

theorem checked_part_6 :
    farSeedProductListCheck (twoExteriorProducts (((((twoExteriorLeftFactors.drop 4).drop 5).drop 6).drop 7).drop 11)) = true :=
  check_take_drop (lefts := lefts) (n := 6) checked_block_1
    (checked_block_2)

end OMA.Erdos1052Z11FarTwoSeedShapeThrough1726
