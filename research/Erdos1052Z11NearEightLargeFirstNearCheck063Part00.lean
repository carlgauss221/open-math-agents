import Erdos1052Z11NearEightLargeFirstNearCheck062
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

theorem nearEightLargeFirstNearBlock101Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock101Head1SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeFirstNearBlock101Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock101Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock101Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock101Head1SplitS0Split)

theorem nearEightLargeFirstNearBlock101Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 2450808588881491496767 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 2450808588881491496767 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 2450808588881491496767 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 2450808588881491496767 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 2450808588881491496767 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 2450808588881491496767 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 2450808588881491496767 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock101Head1SplitS1SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock101Head1SplitS1SplitT1
    (nearEightLargeFirstNearBlock101Head1SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock101Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [2450808588881491496767])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock101Head1SplitS1Split)

theorem nearEightLargeFirstNearBlock101Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 421232720687428272127, 1729323243444820508671) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock101Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock101Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock101Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock101Head1SplitS3
    (nearEightLargeFirstNearBlock101Head1SplitTail))))

theorem nearEightLargeFirstNearBlock101Head1 :
    ((squareFirstNearHeads101.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads101.drop 1).take 1 = [(177917354031751407391, 421232720687428272127, 1729323243444820508671)])
    nearEightLargeFirstNearBlock101Head1Split

theorem nearEightLargeFirstNearBlock101Tail :
    (squareFirstNearHeads101.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101 :
    squareFirstNearHeads101.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock101Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock101Head1
    (nearEightLargeFirstNearBlock101Tail))

theorem nearEightLargeFirstNearBlock102Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1994594657339799240703 ([177917354031751407391,421232720687428272127,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1994594657339799240703 ([177917354031751407391,421232720687428272127,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
