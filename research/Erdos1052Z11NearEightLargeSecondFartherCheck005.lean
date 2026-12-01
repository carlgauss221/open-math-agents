import Erdos1052Z11NearEightLargeSecondFartherCheck005Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck004
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondFartherHeads

namespace OMA.Erdos1052Z11NearEightLargePrefixTraversal

open OMA.Erdos1052Z11NearSquareNumerics
open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareFourthChoices squareFifthChoices squareSixthChoices)
open OMA.Erdos1052Z11NearFifthDenominatorTraversal
open OMA.Erdos1052Z11NearEightLargeWindows (nearEightLargeMayFillGap)
open OMA.Erdos1052Z11NearEightLargeLateTraversal (nearEightLargeAtSixth)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)
open OMA.Erdos1052Z11NearExactTwelveEighthCritical (verified_singleton_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem nearEightLargeSecondFartherBlock8Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 314422407899058274303, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock8Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock8Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock8Head2SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock8Head2SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondFartherBlock8Head2SplitS4
    (nearEightLargeSecondFartherBlock8Head2SplitTail)))))

theorem nearEightLargeSecondFartherBlock8Head2 :
    ((squareSecondFartherHeads8.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads8.drop 2).take 1 = [(62331255119565671263, 314422407899058274303, 487300670404803166207)])
    nearEightLargeSecondFartherBlock8Head2Split

theorem nearEightLargeSecondFartherBlock8Tail :
    (squareSecondFartherHeads8.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8 :
    squareSecondFartherHeads8.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock8Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock8Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock8Head2
    (nearEightLargeSecondFartherBlock8Tail)))

theorem nearEightLargeSecondFartherBlock9Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 527497616439822516223 ([62331255119565671263,314422407899058274303,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 527497616439822516223 ([62331255119565671263,314422407899058274303,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 527497616439822516223 ([62331255119565671263,314422407899058274303,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 527497616439822516223 ([62331255119565671263,314422407899058274303,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 527497616439822516223 ([62331255119565671263,314422407899058274303,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 527497616439822516223 ([62331255119565671263,314422407899058274303,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
