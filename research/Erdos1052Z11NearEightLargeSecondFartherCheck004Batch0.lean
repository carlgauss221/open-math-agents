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

theorem nearEightLargeSecondFartherBlock6Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 ([62331255119565671263,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 222800780807521697791, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock6Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock6Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock6Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondFartherBlock6Head1SplitS3
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondFartherBlock6Head1SplitS4
    (nearEightLargeSecondFartherBlock6Head1SplitTail)))))

theorem nearEightLargeSecondFartherBlock6Head1 :
    ((squareSecondFartherHeads6.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads6.drop 1).take 1 = [(62331255119565671263, 222800780807521697791, 574669824898593973831)])
    nearEightLargeSecondFartherBlock6Head1Split

theorem nearEightLargeSecondFartherBlock6Tail :
    (squareSecondFartherHeads6.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6 :
    squareSecondFartherHeads6.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock6Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock6Head1
    (nearEightLargeSecondFartherBlock6Tail))

theorem nearEightLargeSecondFartherBlock7Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 921302829984080986111 (extendProducts ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 921302829984080986111 (extendProducts ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
