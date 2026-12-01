import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck002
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

theorem nearEightLargeSecondFartherBlock5Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1545350439897193424527 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1545350439897193424527 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1545350439897193424527 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock5Head0SplitS2SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondFartherBlock5Head0SplitS2SplitT1
    (nearEightLargeSecondFartherBlock5Head0SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock5Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock5Head0SplitS2Split)

theorem nearEightLargeSecondFartherBlock5Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 7).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock5Head0SplitS3SplitT0
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock5Head0SplitS3SplitT1
    (nearEightLargeSecondFartherBlock5Head0SplitS3SplitTail))

theorem nearEightLargeSecondFartherBlock5Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock5Head0SplitS3Split)

theorem nearEightLargeSecondFartherBlock5Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 222800780807521697791, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock5Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock5Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock5Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock5Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock5Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondFartherBlock5Head0SplitS5
    (nearEightLargeSecondFartherBlock5Head0SplitTail))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
