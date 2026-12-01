import Erdos1052Z11NearEightLargeFirstNearCheck093Part00
import Erdos1052Z11NearEightLargeFirstNearCheck093Part01
import Erdos1052Z11NearEightLargeFirstNearCheck093Part02
import Erdos1052Z11NearEightLargeFirstNearCheck092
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

theorem nearEightLargeFirstNearBlock148Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 2).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock148Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock148Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock148Head0SplitS4SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock148Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock148Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock148Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [2450808588881491496767])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock148Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock148Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock148Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock148Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock148Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock148Head0SplitS5SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstNearBlock148Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock148Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock148Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock148Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock148Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock148Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock148Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock148Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 314422407899058274303, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock148Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock148Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock148Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock148Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock148Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock148Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock148Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeFirstNearBlock148Head0SplitS7
    (nearEightLargeFirstNearBlock148Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock148Head0 :
    ((squareFirstNearHeads148.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads148.drop 0).take 1 = [(222800780807521697791, 314422407899058274303, 921302829984080986111)])
    nearEightLargeFirstNearBlock148Head0Split

theorem nearEightLargeFirstNearBlock148Tail :
    (squareFirstNearHeads148.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock148 :
    squareFirstNearHeads148.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock148Head0
    (nearEightLargeFirstNearBlock148Tail)

theorem nearEightLargeFirstNearBlock149Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
