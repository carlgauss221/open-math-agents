import Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic

namespace OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks

open OMA.Erdos1052Z11FarSmallBinaryCoreOrderArithmetic (smallCoreListCheck)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500

private theorem rest_two_exterior_block_0 :
    smallCoreListCheck (twoExteriorProducts ((twoExteriorLeftFactors.drop 16).take 5)) = true := by
  decide +kernel

private theorem rest_two_exterior_block_1 :
    smallCoreListCheck (twoExteriorProducts (((twoExteriorLeftFactors.drop 16).drop 5).take 6)) = true := by
  decide +kernel

private theorem rest_two_exterior_block_2 :
    smallCoreListCheck (twoExteriorProducts ((((twoExteriorLeftFactors.drop 16).drop 5).drop 6).take 7)) = true := by
  decide +kernel

private theorem rest_two_exterior_block_3 :
    smallCoreListCheck (twoExteriorProducts (((((twoExteriorLeftFactors.drop 16).drop 5).drop 6).drop 7).take 9)) = true := by
  decide +kernel

private theorem rest_two_exterior_block_4 :
    smallCoreListCheck (twoExteriorProducts (((((twoExteriorLeftFactors.drop 16).drop 5).drop 6).drop 7).drop 9)) = true := by
  decide +kernel

theorem two_exterior_rest_checked :
    smallCoreListCheck (twoExteriorProducts (twoExteriorLeftFactors.drop 16)) = true :=
  two_exterior_check_take_drop (lefts := (twoExteriorLeftFactors.drop 16)) (n := 5)
    rest_two_exterior_block_0
    (two_exterior_check_take_drop (lefts := ((twoExteriorLeftFactors.drop 16).drop 5)) (n := 6)
      rest_two_exterior_block_1
      (two_exterior_check_take_drop (lefts := (((twoExteriorLeftFactors.drop 16).drop 5).drop 6)) (n := 7)
        rest_two_exterior_block_2
        (two_exterior_check_take_drop (lefts := ((((twoExteriorLeftFactors.drop 16).drop 5).drop 6).drop 7)) (n := 9)
          rest_two_exterior_block_3
          rest_two_exterior_block_4)))

end OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks
