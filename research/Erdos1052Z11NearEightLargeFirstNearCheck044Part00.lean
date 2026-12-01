import Erdos1052Z11NearEightLargeFirstNearCheck043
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

theorem nearEightLargeFirstNearBlock72Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock72Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock72Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock72Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstNearBlock72Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock72Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock72Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock72Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock72Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock72Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock72Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock72Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock72Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 314422407899058274303, 2721148123422585257983) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock72Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock72Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock72Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock72Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock72Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock72Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock72Head0SplitS6
    (nearEightLargeFirstNearBlock72Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock72Head0 :
    ((squareFirstNearHeads72.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads72.drop 0).take 1 = [(177917354031751407391, 314422407899058274303, 2721148123422585257983)])
    nearEightLargeFirstNearBlock72Head0Split

theorem nearEightLargeFirstNearBlock72Tail :
    (squareFirstNearHeads72.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock72 :
    squareFirstNearHeads72.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock72Head0
    (nearEightLargeFirstNearBlock72Tail)

theorem nearEightLargeFirstNearBlock73Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 6586324892829310687651 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 6586324892829310687651 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
