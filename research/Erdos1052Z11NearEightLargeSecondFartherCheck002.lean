import Erdos1052Z11NearEightLargeSecondFartherCheck002Batch3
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

theorem nearEightLargeSecondFartherBlock4Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 222800780807521697791, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock4Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock4Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock4Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock4Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock4Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondFartherBlock4Head0SplitS5
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeSecondFartherBlock4Head0SplitS6
    (nearEightLargeSecondFartherBlock4Head0SplitTail)))))))

theorem nearEightLargeSecondFartherBlock4Head0 :
    ((squareSecondFartherHeads4.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads4.drop 0).take 1 = [(62331255119565671263, 222800780807521697791, 342821937246779184127)])
    nearEightLargeSecondFartherBlock4Head0Split

theorem nearEightLargeSecondFartherBlock4Tail :
    (squareSecondFartherHeads4.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock4 :
    squareSecondFartherHeads4.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock4Head0
    (nearEightLargeSecondFartherBlock4Tail)

theorem nearEightLargeSecondFartherBlock5Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1545350439897193424527 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1545350439897193424527 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1545350439897193424527 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1545350439897193424527 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
