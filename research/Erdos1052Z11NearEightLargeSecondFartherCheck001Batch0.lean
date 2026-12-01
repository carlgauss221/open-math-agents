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

theorem nearEightLargeSecondFartherBlock1Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 891203123142730227457 ([62331255119565671263,177917354031751407391,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 177917354031751407391, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock1Head1SplitS0
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock1Head1SplitS1
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock1Head1SplitS2
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondFartherBlock1Head1SplitS3
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeSecondFartherBlock1Head1SplitS4
    (nearEightLargeSecondFartherBlock1Head1SplitTail)))))

theorem nearEightLargeSecondFartherBlock1Head1 :
    ((squareSecondFartherHeads1.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads1.drop 1).take 1 = [(62331255119565671263, 177917354031751407391, 891203123142730227457)])
    nearEightLargeSecondFartherBlock1Head1Split

theorem nearEightLargeSecondFartherBlock1Tail :
    (squareSecondFartherHeads1.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1 :
    squareSecondFartherHeads1.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock1Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock1Head1
    (nearEightLargeSecondFartherBlock1Tail))

theorem nearEightLargeSecondFartherBlock2Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock2Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
