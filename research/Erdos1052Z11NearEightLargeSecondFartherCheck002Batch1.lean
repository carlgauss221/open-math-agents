import Erdos1052Z11NearEightLargeSecondFartherCheck002Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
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

theorem nearEightLargeSecondFartherBlock3Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock3Head3SplitS1Split)

theorem nearEightLargeSecondFartherBlock3Head3SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head3SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head3SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 222800780807521697791, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock3Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock3Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock3Head3SplitS2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondFartherBlock3Head3SplitS3
    (nearEightLargeSecondFartherBlock3Head3SplitTail))))

theorem nearEightLargeSecondFartherBlock3Head3 :
    ((squareSecondFartherHeads3.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads3.drop 8).take 1 = [(62331255119565671263, 222800780807521697791, 314422407899058274303)])
    nearEightLargeSecondFartherBlock3Head3Split

theorem nearEightLargeSecondFartherBlock3Tail :
    (squareSecondFartherHeads3.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3 :
    squareSecondFartherHeads3.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock3Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock3Head1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondFartherBlock3Head2
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondFartherBlock3Head3
    (nearEightLargeSecondFartherBlock3Tail))))

theorem nearEightLargeSecondFartherBlock4Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 1534538522631621049663 (extendProducts ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 1534538522631621049663 (extendProducts ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock4Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 1534538522631621049663 (extendProducts ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 1534538522631621049663 (extendProducts ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock4Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 1534538522631621049663 (extendProducts ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 1534538522631621049663 (extendProducts ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock4Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 1534538522631621049663 (extendProducts ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock4Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondFartherBlock4Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock4Head0SplitS0SplitTail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
