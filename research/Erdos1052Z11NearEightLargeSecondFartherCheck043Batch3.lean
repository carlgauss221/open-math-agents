import Erdos1052Z11NearEightLargeSecondFartherCheck043Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck042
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

theorem nearEightLargeSecondFartherBlock67Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock67Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock67Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (177917354031751407391, 202913604079687311403, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock67Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondFartherBlock67Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondFartherBlock67Head1SplitS2
    (nearEightLargeSecondFartherBlock67Head1SplitTail)))

theorem nearEightLargeSecondFartherBlock67Head1 :
    ((squareSecondFartherHeads67.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads67.drop 2).take 1 = [(177917354031751407391, 202913604079687311403, 222800780807521697791)])
    nearEightLargeSecondFartherBlock67Head1Split

theorem nearEightLargeSecondFartherBlock67Head2 :
    ((squareSecondFartherHeads67.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock67Head3 :
    ((squareSecondFartherHeads67.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock67Head4 :
    ((squareSecondFartherHeads67.drop 10).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock67Head5 :
    ((squareSecondFartherHeads67.drop 12).take 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock67Tail :
    (squareSecondFartherHeads67.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock67 :
    squareSecondFartherHeads67.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock67Head0
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock67Head1
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock67Head2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock67Head3
    (all_of_parent_slice (i := 10) (k := 2) nearEightLargeSecondFartherBlock67Head4
    (all_of_parent_slice (i := 12) (k := 12) nearEightLargeSecondFartherBlock67Head5
    (nearEightLargeSecondFartherBlock67Tail))))))

theorem nearEightLargeSecondFartherBlock68Head0 :
    ((squareSecondFartherHeads68.drop 0).take 15).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock68Head1 :
    ((squareSecondFartherHeads68.drop 15).take 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
