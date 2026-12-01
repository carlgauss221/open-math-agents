import Erdos1052Z11NearEightLargeSecondFartherCheck004Batch1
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

theorem nearEightLargeSecondFartherBlock7Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 222800780807521697791, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock7Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock7Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock7Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock7Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock7Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondFartherBlock7Head0SplitS5
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeSecondFartherBlock7Head0SplitS6
    (nearEightLargeSecondFartherBlock7Head0SplitTail)))))))

theorem nearEightLargeSecondFartherBlock7Head0 :
    ((squareSecondFartherHeads7.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads7.drop 0).take 1 = [(62331255119565671263, 222800780807521697791, 648147725985517666303)])
    nearEightLargeSecondFartherBlock7Head0Split

theorem nearEightLargeSecondFartherBlock7Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 891203123142730227457 ([62331255119565671263,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 891203123142730227457 ([62331255119565671263,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 891203123142730227457 ([62331255119565671263,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 891203123142730227457 ([62331255119565671263,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 891203123142730227457 ([62331255119565671263,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 891203123142730227457 ([62331255119565671263,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 891203123142730227457 ([62331255119565671263,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 891203123142730227457 ([62331255119565671263,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 222800780807521697791, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock7Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondFartherBlock7Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondFartherBlock7Head1SplitS2
    (nearEightLargeSecondFartherBlock7Head1SplitTail)))

theorem nearEightLargeSecondFartherBlock7Head1 :
    ((squareSecondFartherHeads7.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads7.drop 1).take 1 = [(62331255119565671263, 222800780807521697791, 891203123142730227457)])
    nearEightLargeSecondFartherBlock7Head1Split

theorem nearEightLargeSecondFartherBlock7Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
