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

theorem nearEightLargeFirstFartherBlock86Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock86Head0SplitS10 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock86Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 16).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock86Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 177917354031751407391, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock86Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock86Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock86Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock86Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock86Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock86Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock86Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock86Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock86Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeFirstFartherBlock86Head0SplitS9
    (all_of_parent_slice (i := 12) (k := 4) nearEightLargeFirstFartherBlock86Head0SplitS10
    (nearEightLargeFirstFartherBlock86Head0SplitTail)))))))))))

theorem nearEightLargeFirstFartherBlock86Head0 :
    ((squareFirstFartherHeads86.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads86.drop 0).take 1 = [(81018465710462545231, 177917354031751407391, 383634630657928331263)])
    nearEightLargeFirstFartherBlock86Head0Split

theorem nearEightLargeFirstFartherBlock86Tail :
    (squareFirstFartherHeads86.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock86 :
    squareFirstFartherHeads86.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock86Head0
    (nearEightLargeFirstFartherBlock86Tail)

theorem nearEightLargeFirstFartherBlock87Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 498650091216252698623 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 498650091216252698623 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock87Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 498650091216252698623 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 4).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 498650091216252698623 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock87Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 498650091216252698623 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 498650091216252698623 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock87Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 498650091216252698623 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock87Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 9) nearEightLargeFirstFartherBlock87Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock87Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock87Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [498650091216252698623])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock87Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock87Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
