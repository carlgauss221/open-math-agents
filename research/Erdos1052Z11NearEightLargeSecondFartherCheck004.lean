import Erdos1052Z11NearEightLargeSecondFartherCheck004Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck003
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

theorem nearEightLargeSecondFartherBlock7Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head2SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 222800780807521697791, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock7Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock7Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondFartherBlock7Head2SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock7Head2SplitS3
    (nearEightLargeSecondFartherBlock7Head2SplitTail))))

theorem nearEightLargeSecondFartherBlock7Head2 :
    ((squareSecondFartherHeads7.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads7.drop 2).take 1 = [(62331255119565671263, 222800780807521697791, 921302829984080986111)])
    nearEightLargeSecondFartherBlock7Head2Split

theorem nearEightLargeSecondFartherBlock7Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 935394667426513682431 ([62331255119565671263,222800780807521697791,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 935394667426513682431 ([62331255119565671263,222800780807521697791,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 935394667426513682431 ([62331255119565671263,222800780807521697791,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 935394667426513682431 ([62331255119565671263,222800780807521697791,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head3SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 935394667426513682431 ([62331255119565671263,222800780807521697791,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 935394667426513682431 ([62331255119565671263,222800780807521697791,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 222800780807521697791, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock7Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondFartherBlock7Head3SplitS1
    (nearEightLargeSecondFartherBlock7Head3SplitTail))

theorem nearEightLargeSecondFartherBlock7Head3 :
    ((squareSecondFartherHeads7.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads7.drop 3).take 1 = [(62331255119565671263, 222800780807521697791, 935394667426513682431)])
    nearEightLargeSecondFartherBlock7Head3Split

theorem nearEightLargeSecondFartherBlock7Head4 :
    ((squareSecondFartherHeads7.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
