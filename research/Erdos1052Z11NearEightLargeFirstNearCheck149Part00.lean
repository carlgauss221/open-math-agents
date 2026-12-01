import Erdos1052Z11NearEightLargeFirstNearCheck148
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem nearEightLargeFirstNearBlock233Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock233Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock233Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock233Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock233Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock233Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 12).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock233Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock233Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 383634630657928331263, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock233Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock233Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock233Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock233Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock233Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock233Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock233Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock233Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeFirstNearBlock233Head0SplitS8
    (all_of_parent_slice (i := 12) (k := 2) nearEightLargeFirstNearBlock233Head0SplitS9
    (nearEightLargeFirstNearBlock233Head0SplitTail))))))))))

theorem nearEightLargeFirstNearBlock233Head0 :
    ((squareFirstNearHeads233.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads233.drop 0).take 1 = [(342821937246779184127, 383634630657928331263, 487300670404803166207)])
    nearEightLargeFirstNearBlock233Head0Split

theorem nearEightLargeFirstNearBlock233Tail :
    (squareFirstNearHeads233.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock233 :
    squareFirstNearHeads233.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock233Head0
    (nearEightLargeFirstNearBlock233Tail)

theorem nearEightLargeFirstNearBlock234Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock234Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock234Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock234Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock234Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock234Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock234Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock234Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock234Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
