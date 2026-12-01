import Erdos1052Z11NearEightLargeSecondFartherCheck030Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck029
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

theorem nearEightLargeSecondFartherBlock46Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 1534538522631621049663 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 1534538522631621049663 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock46Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 1534538522631621049663 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock46Head0SplitS7SplitT0
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock46Head0SplitS7SplitT1
    (nearEightLargeSecondFartherBlock46Head0SplitS7SplitTail))

theorem nearEightLargeSecondFartherBlock46Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock46Head0SplitS7Split)

theorem nearEightLargeSecondFartherBlock46Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock46Head0SplitS9 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock46Head0SplitS10 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock46Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 16).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock46Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 177917354031751407391, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock46Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock46Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock46Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock46Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock46Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock46Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock46Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock46Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondFartherBlock46Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 2) nearEightLargeSecondFartherBlock46Head0SplitS9
    (all_of_parent_slice (i := 11) (k := 5) nearEightLargeSecondFartherBlock46Head0SplitS10
    (nearEightLargeSecondFartherBlock46Head0SplitTail)))))))))))

theorem nearEightLargeSecondFartherBlock46Head0 :
    ((squareSecondFartherHeads46.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads46.drop 0).take 1 = [(81018465710462545231, 177917354031751407391, 222800780807521697791)])
    nearEightLargeSecondFartherBlock46Head0Split

theorem nearEightLargeSecondFartherBlock46Tail :
    (squareSecondFartherHeads46.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock46 :
    squareSecondFartherHeads46.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock46Head0
    (nearEightLargeSecondFartherBlock46Tail)

theorem nearEightLargeSecondFartherBlock47Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
