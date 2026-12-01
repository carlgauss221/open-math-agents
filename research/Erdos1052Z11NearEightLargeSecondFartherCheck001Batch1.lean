import Erdos1052Z11NearEightLargeSecondFartherCheck001Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck000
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

theorem nearEightLargeSecondFartherBlock2Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock2Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock2Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock2Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock2Head0SplitS2SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeSecondFartherBlock2Head0SplitS2SplitT1
    (nearEightLargeSecondFartherBlock2Head0SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock2Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock2Head0SplitS2Split)

theorem nearEightLargeSecondFartherBlock2Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock2Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock2Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock2Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock2Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock2Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 177917354031751407391, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock2Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock2Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock2Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock2Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock2Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock2Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondFartherBlock2Head0SplitS6
    (nearEightLargeSecondFartherBlock2Head0SplitTail)))))))

theorem nearEightLargeSecondFartherBlock2Head0 :
    ((squareSecondFartherHeads2.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads2.drop 0).take 1 = [(62331255119565671263, 177917354031751407391, 921302829984080986111)])
    nearEightLargeSecondFartherBlock2Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
