import Erdos1052Z11NearEightLargeFirstNearCheck112Part00
import Erdos1052Z11NearEightLargeFirstNearCheck112Part01
import Erdos1052Z11NearEightLargeFirstNearCheck112Part02
import Erdos1052Z11NearEightLargeFirstNearCheck111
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

theorem nearEightLargeFirstNearBlock174Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock174Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock174Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock174Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 421232720687428272127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock174Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock174Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock174Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock174Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock174Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock174Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstNearBlock174Head0SplitS6
    (nearEightLargeFirstNearBlock174Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock174Head0 :
    ((squareFirstNearHeads174.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads174.drop 0).take 1 = [(222800780807521697791, 421232720687428272127, 487300670404803166207)])
    nearEightLargeFirstNearBlock174Head0Split

theorem nearEightLargeFirstNearBlock174Tail :
    (squareFirstNearHeads174.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock174 :
    squareFirstNearHeads174.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock174Head0
    (nearEightLargeFirstNearBlock174Tail)

theorem nearEightLargeFirstNearBlock175Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock175Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock175Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 5).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock175Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock175Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock175Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock175Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 9) nearEightLargeFirstNearBlock175Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock175Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock175Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock175Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
