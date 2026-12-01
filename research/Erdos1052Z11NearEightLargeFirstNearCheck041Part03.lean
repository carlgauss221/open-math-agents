import Erdos1052Z11NearEightLargeFirstNearCheck041Part00
import Erdos1052Z11NearEightLargeFirstNearCheck041Part01
import Erdos1052Z11NearEightLargeFirstNearCheck041Part02
import Erdos1052Z11NearEightLargeFirstNearCheck040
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

theorem nearEightLargeFirstNearBlock68Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock68Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock68Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 314422407899058274303, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock68Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock68Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock68Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock68Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock68Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock68Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock68Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock68Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeFirstNearBlock68Head0SplitS8
    (nearEightLargeFirstNearBlock68Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock68Head0 :
    ((squareFirstNearHeads68.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads68.drop 0).take 1 = [(177917354031751407391, 314422407899058274303, 1684930904856882839551)])
    nearEightLargeFirstNearBlock68Head0Split

theorem nearEightLargeFirstNearBlock68Tail :
    (squareFirstNearHeads68.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock68 :
    squareFirstNearHeads68.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock68Head0
    (nearEightLargeFirstNearBlock68Tail)

theorem nearEightLargeFirstNearBlock69Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 3).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 12).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock69Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock69Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock69Head0SplitS0SplitT1
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeFirstNearBlock69Head0SplitS0SplitT2
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock69Head0SplitS0SplitT3
    (nearEightLargeFirstNearBlock69Head0SplitS0SplitTail))))

theorem nearEightLargeFirstNearBlock69Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock69Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
