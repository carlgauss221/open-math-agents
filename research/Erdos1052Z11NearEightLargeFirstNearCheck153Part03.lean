import Erdos1052Z11NearEightLargeFirstNearCheck153Part00
import Erdos1052Z11NearEightLargeFirstNearCheck153Part01
import Erdos1052Z11NearEightLargeFirstNearCheck153Part02
import Erdos1052Z11NearEightLargeFirstNearCheck152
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

theorem nearEightLargeFirstNearBlock240Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 935394667426513682431 ([342821937246779184127,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 935394667426513682431 ([342821937246779184127,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head3SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 935394667426513682431 ([342821937246779184127,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 935394667426513682431 ([342821937246779184127,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 421232720687428272127, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock240Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock240Head3SplitS1
    (nearEightLargeFirstNearBlock240Head3SplitTail))

theorem nearEightLargeFirstNearBlock240Head3 :
    ((squareFirstNearHeads240.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads240.drop 3).take 1 = [(342821937246779184127, 421232720687428272127, 935394667426513682431)])
    nearEightLargeFirstNearBlock240Head3Split

theorem nearEightLargeFirstNearBlock240Tail :
    (squareFirstNearHeads240.drop 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240 :
    squareFirstNearHeads240.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock240Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock240Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock240Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock240Head3
    (nearEightLargeFirstNearBlock240Tail))))

theorem nearEightLargeFirstNearBlock241Head0 :
    ((squareFirstNearHeads241.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head1 :
    ((squareFirstNearHeads241.drop 1).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head2SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head2SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head2SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head2SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 574669824898593973831 (extendProducts ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock241Head2SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstNearBlock241Head2SplitS0SplitT1
    (nearEightLargeFirstNearBlock241Head2SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock241Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock241Head2SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
