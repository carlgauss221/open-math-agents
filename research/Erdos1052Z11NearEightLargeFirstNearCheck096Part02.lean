import Erdos1052Z11NearEightLargeFirstNearCheck096Part00
import Erdos1052Z11NearEightLargeFirstNearCheck096Part01
import Erdos1052Z11NearEightLargeFirstNearCheck095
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

theorem nearEightLargeFirstNearBlock153Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1994594657339799240703 ([222800780807521697791,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1994594657339799240703 ([222800780807521697791,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1994594657339799240703 ([222800780807521697791,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1994594657339799240703 ([222800780807521697791,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1994594657339799240703 ([222800780807521697791,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1994594657339799240703 ([222800780807521697791,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 314422407899058274303, 1994594657339799240703) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock153Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstNearBlock153Head2SplitS1
    (nearEightLargeFirstNearBlock153Head2SplitTail))

theorem nearEightLargeFirstNearBlock153Head2 :
    ((squareFirstNearHeads153.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads153.drop 2).take 1 = [(222800780807521697791, 314422407899058274303, 1994594657339799240703)])
    nearEightLargeFirstNearBlock153Head2Split

theorem nearEightLargeFirstNearBlock153Head3 :
    ((squareFirstNearHeads153.drop 3).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Tail :
    (squareFirstNearHeads153.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153 :
    squareFirstNearHeads153.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock153Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock153Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock153Head2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock153Head3
    (nearEightLargeFirstNearBlock153Tail))))

theorem nearEightLargeFirstNearBlock154Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 60336654983836014215167 (extendProducts ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 60336654983836014215167 (extendProducts ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock154Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 60336654983836014215167 (extendProducts ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)).drop 4).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 60336654983836014215167 (extendProducts ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
