import Erdos1052Z11NearEightLargeFirstNearCheck134Part00
import Erdos1052Z11NearEightLargeFirstNearCheck134Part01
import Erdos1052Z11NearEightLargeFirstNearCheck134Part02
import Erdos1052Z11NearEightLargeFirstNearCheck133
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

theorem nearEightLargeFirstNearBlock210Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock210Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock210Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 342821937246779184127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock210Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock210Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock210Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock210Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock210Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock210Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock210Head0SplitS6
    (nearEightLargeFirstNearBlock210Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock210Head0 :
    ((squareFirstNearHeads210.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads210.drop 0).take 1 = [(314422407899058274303, 342821937246779184127, 487300670404803166207)])
    nearEightLargeFirstNearBlock210Head0Split

theorem nearEightLargeFirstNearBlock210Tail :
    (squareFirstNearHeads210.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock210 :
    squareFirstNearHeads210.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock210Head0
    (nearEightLargeFirstNearBlock210Tail)

theorem nearEightLargeFirstNearBlock211Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 921302829984080986111 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 921302829984080986111 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock211Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 921302829984080986111 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 3).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 921302829984080986111 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock211Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 921302829984080986111 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 921302829984080986111 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock211Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 921302829984080986111 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock211Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock211Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock211Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock211Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock211Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock211Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 935394667426513682431 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 935394667426513682431 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock211Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 935394667426513682431 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 935394667426513682431 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock211Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 935394667426513682431 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 935394667426513682431 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock211Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 935394667426513682431 (extendProducts ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock211Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstNearBlock211Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock211Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock211Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 ([314422407899058274303,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock211Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
