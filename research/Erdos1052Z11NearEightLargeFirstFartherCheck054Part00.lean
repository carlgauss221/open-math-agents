import Erdos1052Z11NearEightLargeFirstFartherCheck053
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem nearEightLargeFirstFartherBlock83Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 1534538522631621049663 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 1534538522631621049663 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock83Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 1534538522631621049663 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 1534538522631621049663 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock83Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 1534538522631621049663 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 1534538522631621049663 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock83Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 1534538522631621049663 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock83Head0SplitS7SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstFartherBlock83Head0SplitS7SplitT1
    (nearEightLargeFirstFartherBlock83Head0SplitS7SplitTail))

theorem nearEightLargeFirstFartherBlock83Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock83Head0SplitS7Split)

theorem nearEightLargeFirstFartherBlock83Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock83Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock83Head0SplitS10 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock83Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 17).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock83Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 177917354031751407391, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock83Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock83Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock83Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock83Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock83Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock83Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock83Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock83Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock83Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock83Head0SplitS9
    (all_of_parent_slice (i := 10) (k := 7) nearEightLargeFirstFartherBlock83Head0SplitS10
    (nearEightLargeFirstFartherBlock83Head0SplitTail)))))))))))

theorem nearEightLargeFirstFartherBlock83Head0 :
    ((squareFirstFartherHeads83.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads83.drop 0).take 1 = [(81018465710462545231, 177917354031751407391, 222800780807521697791)])
    nearEightLargeFirstFartherBlock83Head0Split

theorem nearEightLargeFirstFartherBlock83Tail :
    (squareFirstFartherHeads83.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock83 :
    squareFirstFartherHeads83.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock83Head0
    (nearEightLargeFirstFartherBlock83Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
