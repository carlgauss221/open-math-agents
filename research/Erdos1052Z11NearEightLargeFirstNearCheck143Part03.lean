import Erdos1052Z11NearEightLargeFirstNearCheck143Part00
import Erdos1052Z11NearEightLargeFirstNearCheck143Part01
import Erdos1052Z11NearEightLargeFirstNearCheck143Part02
import Erdos1052Z11NearEightLargeFirstNearCheck142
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

theorem nearEightLargeFirstNearBlock225Head3SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 935394667426513682431 ([314422407899058274303,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 935394667426513682431 ([314422407899058274303,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock225Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 421232720687428272127, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock225Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock225Head3SplitS1
    (nearEightLargeFirstNearBlock225Head3SplitTail))

theorem nearEightLargeFirstNearBlock225Head3 :
    ((squareFirstNearHeads225.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads225.drop 3).take 1 = [(314422407899058274303, 421232720687428272127, 935394667426513682431)])
    nearEightLargeFirstNearBlock225Head3Split

theorem nearEightLargeFirstNearBlock225Tail :
    (squareFirstNearHeads225.drop 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock225 :
    squareFirstNearHeads225.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock225Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock225Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock225Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock225Head3
    (nearEightLargeFirstNearBlock225Tail))))

theorem nearEightLargeFirstNearBlock226Head0 :
    ((squareFirstNearHeads226.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head1 :
    ((squareFirstNearHeads226.drop 1).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head2SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head2SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head2SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head2SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock226Head2SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock226Head2SplitS1SplitT1
    (nearEightLargeFirstNearBlock226Head2SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock226Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock226Head2SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
