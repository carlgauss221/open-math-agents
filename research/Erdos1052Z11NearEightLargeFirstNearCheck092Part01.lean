import Erdos1052Z11NearEightLargeFirstNearCheck092Part00
import Erdos1052Z11NearEightLargeFirstNearCheck091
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

theorem nearEightLargeFirstNearBlock146Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10884592478940280645777 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10884592478940280645777 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock146Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10884592478940280645777 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10884592478940280645777 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock146Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10884592478940280645777 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10884592478940280645777 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock146Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10884592478940280645777 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock146Head0SplitS5SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock146Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock146Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock146Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [10884592478940280645777])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock146Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock146Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10953302443211727306751 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10953302443211727306751 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock146Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10953302443211727306751 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10953302443211727306751 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock146Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10953302443211727306751 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10953302443211727306751 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock146Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 10953302443211727306751 (extendProducts ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock146Head0SplitS6SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock146Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock146Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock146Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1 = [10953302443211727306751])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock146Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock146Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock146Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock146Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 ([222800780807521697791,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock146Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 314422407899058274303, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock146Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock146Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock146Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock146Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock146Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock146Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock146Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock146Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstNearBlock146Head0SplitS8
    (nearEightLargeFirstNearBlock146Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock146Head0 :
    ((squareFirstNearHeads146.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads146.drop 0).take 1 = [(222800780807521697791, 314422407899058274303, 648147725985517666303)])
    nearEightLargeFirstNearBlock146Head0Split

theorem nearEightLargeFirstNearBlock146Tail :
    (squareFirstNearHeads146.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock146 :
    squareFirstNearHeads146.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock146Head0
    (nearEightLargeFirstNearBlock146Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
