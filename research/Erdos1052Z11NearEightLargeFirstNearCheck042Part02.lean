import Erdos1052Z11NearEightLargeFirstNearCheck042Part00
import Erdos1052Z11NearEightLargeFirstNearCheck042Part01
import Erdos1052Z11NearEightLargeFirstNearCheck041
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

theorem nearEightLargeFirstNearBlock69Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 17383762203182467708417 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 17383762203182467708417)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 17383762203182467708417 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 17383762203182467708417 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 17383762203182467708417)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 17383762203182467708417 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 17383762203182467708417 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 17383762203182467708417)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 17383762203182467708417 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 17383762203182467708417 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 17383762203182467708417) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock69Head0SplitS6SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock69Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock69Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock69Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1 = [17383762203182467708417])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock69Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock69Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 18505519322966204489971 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 18505519322966204489971 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 18505519322966204489971 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 18505519322966204489971 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 18505519322966204489971 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 18505519322966204489971 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 18505519322966204489971 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock69Head0SplitS7SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock69Head0SplitS7SplitT1
    (nearEightLargeFirstNearBlock69Head0SplitS7SplitTail))

theorem nearEightLargeFirstNearBlock69Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock69Head0SplitS7Split)

theorem nearEightLargeFirstNearBlock69Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 314422407899058274303, 1994594657339799240703) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock69Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock69Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock69Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock69Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock69Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock69Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock69Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock69Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock69Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstNearBlock69Head0SplitS9
    (nearEightLargeFirstNearBlock69Head0SplitTail))))))))))

theorem nearEightLargeFirstNearBlock69Head0 :
    ((squareFirstNearHeads69.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads69.drop 0).take 1 = [(177917354031751407391, 314422407899058274303, 1994594657339799240703)])
    nearEightLargeFirstNearBlock69Head0Split

theorem nearEightLargeFirstNearBlock69Tail :
    (squareFirstNearHeads69.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69 :
    squareFirstNearHeads69.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock69Head0
    (nearEightLargeFirstNearBlock69Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
