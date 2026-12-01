import Erdos1052Z11NearEightLargeFirstFartherCheck057Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck056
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

theorem nearEightLargeFirstFartherBlock87Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock87Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock87Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 177917354031751407391, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock87Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock87Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock87Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock87Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock87Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstFartherBlock87Head0SplitS5
    (nearEightLargeFirstFartherBlock87Head0SplitTail))))))

theorem nearEightLargeFirstFartherBlock87Head0 :
    ((squareFirstFartherHeads87.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads87.drop 0).take 1 = [(81018465710462545231, 177917354031751407391, 487300670404803166207)])
    nearEightLargeFirstFartherBlock87Head0Split

theorem nearEightLargeFirstFartherBlock87Tail :
    (squareFirstFartherHeads87.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock87 :
    squareFirstFartherHeads87.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock87Head0
    (nearEightLargeFirstFartherBlock87Tail)

theorem nearEightLargeFirstFartherBlock88Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 4).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock88Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 9) nearEightLargeFirstFartherBlock88Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock88Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock88Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [527497616439822516223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock88Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock88Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 9).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeFirstFartherBlock88Head0SplitS1SplitT0
    (all_of_parent_slice (i := 9) (k := 2) nearEightLargeFirstFartherBlock88Head0SplitS1SplitT1
    (nearEightLargeFirstFartherBlock88Head0SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock88Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 498650091216252698623 ([81018465710462545231,177917354031751407391,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock88Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
