import Erdos1052Z11NearEightLargeFirstNearCheck048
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

theorem nearEightLargeFirstNearBlock80Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock80Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock80Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock80Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 342821937246779184127, 2450808588881491496767) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock80Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock80Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock80Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock80Head1SplitS3
    (nearEightLargeFirstNearBlock80Head1SplitTail))))

theorem nearEightLargeFirstNearBlock80Head1 :
    ((squareFirstNearHeads80.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads80.drop 1).take 1 = [(177917354031751407391, 342821937246779184127, 2450808588881491496767)])
    nearEightLargeFirstNearBlock80Head1Split

theorem nearEightLargeFirstNearBlock80Tail :
    (squareFirstNearHeads80.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock80 :
    squareFirstNearHeads80.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock80Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock80Head1
    (nearEightLargeFirstNearBlock80Tail))

theorem nearEightLargeFirstNearBlock81Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 3011361496229313396223 (extendProducts ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 3011361496229313396223 (extendProducts ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock81Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 3011361496229313396223 (extendProducts ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 3011361496229313396223 (extendProducts ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock81Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 3011361496229313396223 (extendProducts ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 3011361496229313396223 (extendProducts ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock81Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 3011361496229313396223 (extendProducts ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock81Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock81Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock81Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock81Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock81Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock81Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2721148123422585257983 ([177917354031751407391,342821937246779184127,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
