import Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic

namespace OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks

open OMA.Erdos1052Z11FarSmallBinaryCoreOrderArithmetic (smallCoreListCheck)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500

private theorem first_two_exterior_block_0 :
    smallCoreListCheck (twoExteriorProducts ((twoExteriorLeftFactors.take 16).take 3)) = true := by
  decide +kernel

private theorem first_two_exterior_block_1 :
    smallCoreListCheck (twoExteriorProducts (((twoExteriorLeftFactors.take 16).drop 3).take 3)) = true := by
  decide +kernel

private theorem first_two_exterior_block_2 :
    smallCoreListCheck (twoExteriorProducts ((((twoExteriorLeftFactors.take 16).drop 3).drop 3).take 3)) = true := by
  decide +kernel

private theorem first_two_exterior_block_3 :
    smallCoreListCheck (twoExteriorProducts (((((twoExteriorLeftFactors.take 16).drop 3).drop 3).drop 3).take 3)) = true := by
  decide +kernel

private theorem first_two_exterior_block_4 :
    smallCoreListCheck (twoExteriorProducts (((((twoExteriorLeftFactors.take 16).drop 3).drop 3).drop 3).drop 3)) = true := by
  decide +kernel

theorem two_exterior_first_checked :
    smallCoreListCheck (twoExteriorProducts (twoExteriorLeftFactors.take 16)) = true :=
  two_exterior_check_take_drop (lefts := (twoExteriorLeftFactors.take 16)) (n := 3)
    first_two_exterior_block_0
    (two_exterior_check_take_drop (lefts := ((twoExteriorLeftFactors.take 16).drop 3)) (n := 3)
      first_two_exterior_block_1
      (two_exterior_check_take_drop (lefts := (((twoExteriorLeftFactors.take 16).drop 3).drop 3)) (n := 3)
        first_two_exterior_block_2
        (two_exterior_check_take_drop (lefts := ((((twoExteriorLeftFactors.take 16).drop 3).drop 3).drop 3)) (n := 3)
          first_two_exterior_block_3
          first_two_exterior_block_4)))

end OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks
