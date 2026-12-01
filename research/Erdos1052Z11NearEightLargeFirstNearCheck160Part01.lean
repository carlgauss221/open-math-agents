import Erdos1052Z11NearEightLargeFirstNearCheck160Part00
import Erdos1052Z11NearEightLargeFirstNearCheck159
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

theorem nearEightLargeFirstNearBlock250Head4SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head4SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head4SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head4SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head4SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 487300670404803166207, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock250Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock250Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock250Head4SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock250Head4SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock250Head4SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock250Head4SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock250Head4SplitS6
    (all_of_parent_slice (i := 9) (k := 4) nearEightLargeFirstNearBlock250Head4SplitS7
    (nearEightLargeFirstNearBlock250Head4SplitTail))))))))

theorem nearEightLargeFirstNearBlock250Head4 :
    ((squareFirstNearHeads250.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads250.drop 10).take 1 = [(383634630657928331263, 487300670404803166207, 498650091216252698623)])
    nearEightLargeFirstNearBlock250Head4Split

theorem nearEightLargeFirstNearBlock250Tail :
    (squareFirstNearHeads250.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250 :
    squareFirstNearHeads250.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock250Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock250Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock250Head2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock250Head3
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock250Head4
    (nearEightLargeFirstNearBlock250Tail)))))

theorem nearEightLargeFirstNearBlock251Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock251Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 8).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock251Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock251Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstNearBlock251Head0SplitS0SplitT0
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock251Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock251Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock251Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock251Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
