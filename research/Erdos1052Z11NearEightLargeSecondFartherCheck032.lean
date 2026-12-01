import Erdos1052Z11NearEightLargeSecondFartherCheck032Batch3
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck031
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

theorem nearEightLargeSecondFartherBlock50Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 574669824898593973831 ([81018465710462545231,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 574669824898593973831 ([81018465710462545231,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 574669824898593973831 ([81018465710462545231,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 574669824898593973831 ([81018465710462545231,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 574669824898593973831 ([81018465710462545231,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 574669824898593973831 ([81018465710462545231,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 177917354031751407391, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock50Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 8) nearEightLargeSecondFartherBlock50Head2SplitS1
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondFartherBlock50Head2SplitS2
    (nearEightLargeSecondFartherBlock50Head2SplitTail)))

theorem nearEightLargeSecondFartherBlock50Head2 :
    ((squareSecondFartherHeads50.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads50.drop 2).take 1 = [(81018465710462545231, 177917354031751407391, 574669824898593973831)])
    nearEightLargeSecondFartherBlock50Head2Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
