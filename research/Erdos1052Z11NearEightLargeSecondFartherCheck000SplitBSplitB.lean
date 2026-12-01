import Erdos1052Z11NearEightLargeSecondFartherCheck000SplitBSplitA
import Erdos1052Z11NearEightLargeSecondFartherCheck000SplitA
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

theorem nearEightLargeSecondFartherBlock1Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 1684930904856882839551 (extendProducts ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 1684930904856882839551 (extendProducts ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 1684930904856882839551 (extendProducts ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 1684930904856882839551 (extendProducts ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 1684930904856882839551 (extendProducts ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 1684930904856882839551 (extendProducts ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 1684930904856882839551 (extendProducts ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock1Head0SplitS3SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock1Head0SplitS3SplitT1
    (nearEightLargeSecondFartherBlock1Head0SplitS3SplitTail))

theorem nearEightLargeSecondFartherBlock1Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock1Head0SplitS3Split)

theorem nearEightLargeSecondFartherBlock1Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 177917354031751407391 648147725985517666303 ([62331255119565671263,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock1Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 177917354031751407391, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock1Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock1Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock1Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock1Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock1Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock1Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondFartherBlock1Head0SplitS6
    (nearEightLargeSecondFartherBlock1Head0SplitTail)))))))

theorem nearEightLargeSecondFartherBlock1Head0 :
    ((squareSecondFartherHeads1.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads1.drop 0).take 1 = [(62331255119565671263, 177917354031751407391, 648147725985517666303)])
    nearEightLargeSecondFartherBlock1Head0Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
