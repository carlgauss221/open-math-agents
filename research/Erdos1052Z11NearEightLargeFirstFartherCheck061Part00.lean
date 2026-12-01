import Erdos1052Z11NearEightLargeFirstFartherCheck060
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

theorem nearEightLargeFirstFartherBlock93Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 527497616439822516223 (extendProducts ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock93Head0SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock93Head0SplitS1SplitT1
    (nearEightLargeFirstFartherBlock93Head0SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock93Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [527497616439822516223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock93Head0SplitS1Split)

theorem nearEightLargeFirstFartherBlock93Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 222800780807521697791, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock93Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock93Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock93Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstFartherBlock93Head0SplitS3
    (nearEightLargeFirstFartherBlock93Head0SplitTail))))

theorem nearEightLargeFirstFartherBlock93Head0 :
    ((squareFirstFartherHeads93.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads93.drop 0).take 1 = [(81018465710462545231, 222800780807521697791, 487300670404803166207)])
    nearEightLargeFirstFartherBlock93Head0Split

theorem nearEightLargeFirstFartherBlock93Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 527497616439822516223 (extendProducts ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock93Head1SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock93Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock93Head1SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock93Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [527497616439822516223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock93Head1SplitS0Split)

theorem nearEightLargeFirstFartherBlock93Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 498650091216252698623 ([81018465710462545231,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
