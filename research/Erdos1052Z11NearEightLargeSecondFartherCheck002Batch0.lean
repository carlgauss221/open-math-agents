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

theorem nearEightLargeSecondFartherBlock3Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 1371287748987116736511 ([62331255119565671263,177917354031751407391,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 1371287748987116736511 ([62331255119565671263,177917354031751407391,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 1371287748987116736511 ([62331255119565671263,177917354031751407391,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 1371287748987116736511 ([62331255119565671263,177917354031751407391,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 1371287748987116736511 ([62331255119565671263,177917354031751407391,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 1371287748987116736511 ([62331255119565671263,177917354031751407391,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 177917354031751407391, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock3Head0SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock3Head0SplitS1
    (nearEightLargeSecondFartherBlock3Head0SplitTail))

theorem nearEightLargeSecondFartherBlock3Head0 :
    ((squareSecondFartherHeads3.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads3.drop 0).take 1 = [(62331255119565671263, 177917354031751407391, 1371287748987116736511)])
    nearEightLargeSecondFartherBlock3Head0Split

theorem nearEightLargeSecondFartherBlock3Head1 :
    ((squareSecondFartherHeads3.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head2 :
    ((squareSecondFartherHeads3.drop 2).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head3SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head3SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 6).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head3SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock3Head3SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock3Head3SplitS1SplitT0
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeSecondFartherBlock3Head3SplitS1SplitT1
    (nearEightLargeSecondFartherBlock3Head3SplitS1SplitTail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
