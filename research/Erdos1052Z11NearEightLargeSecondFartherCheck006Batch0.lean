import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck005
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

theorem nearEightLargeSecondFartherBlock9Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 527497616439822516223 ([62331255119565671263,314422407899058274303,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 527497616439822516223 ([62331255119565671263,314422407899058274303,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 527497616439822516223 ([62331255119565671263,314422407899058274303,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 527497616439822516223 ([62331255119565671263,314422407899058274303,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 314422407899058274303, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock9Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock9Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondFartherBlock9Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock9Head0SplitS3
    (nearEightLargeSecondFartherBlock9Head0SplitTail))))

theorem nearEightLargeSecondFartherBlock9Head0 :
    ((squareSecondFartherHeads9.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads9.drop 0).take 1 = [(62331255119565671263, 314422407899058274303, 527497616439822516223)])
    nearEightLargeSecondFartherBlock9Head0Split

theorem nearEightLargeSecondFartherBlock9Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 574669824898593973831 ([62331255119565671263,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 574669824898593973831 ([62331255119565671263,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 574669824898593973831 ([62331255119565671263,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 574669824898593973831 ([62331255119565671263,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 574669824898593973831 ([62331255119565671263,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 574669824898593973831 ([62331255119565671263,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 314422407899058274303, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock9Head1SplitS0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondFartherBlock9Head1SplitS1
    (nearEightLargeSecondFartherBlock9Head1SplitTail))

theorem nearEightLargeSecondFartherBlock9Head1 :
    ((squareSecondFartherHeads9.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads9.drop 1).take 1 = [(62331255119565671263, 314422407899058274303, 574669824898593973831)])
    nearEightLargeSecondFartherBlock9Head1Split

theorem nearEightLargeSecondFartherBlock9Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
