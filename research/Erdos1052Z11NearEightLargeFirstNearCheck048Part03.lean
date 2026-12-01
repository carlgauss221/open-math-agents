import Erdos1052Z11NearEightLargeFirstNearCheck048Part00
import Erdos1052Z11NearEightLargeFirstNearCheck048Part01
import Erdos1052Z11NearEightLargeFirstNearCheck048Part02
import Erdos1052Z11NearEightLargeFirstNearCheck047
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

theorem nearEightLargeFirstNearBlock80Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2190080839788595206463 ([177917354031751407391,342821937246779184127,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2190080839788595206463 ([177917354031751407391,342821937246779184127,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock80Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2190080839788595206463 ([177917354031751407391,342821937246779184127,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2190080839788595206463 ([177917354031751407391,342821937246779184127,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock80Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2190080839788595206463 ([177917354031751407391,342821937246779184127,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2190080839788595206463 ([177917354031751407391,342821937246779184127,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock80Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 342821937246779184127, 2190080839788595206463) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock80Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock80Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock80Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock80Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock80Head0SplitS4
    (nearEightLargeFirstNearBlock80Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock80Head0 :
    ((squareFirstNearHeads80.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads80.drop 0).take 1 = [(177917354031751407391, 342821937246779184127, 2190080839788595206463)])
    nearEightLargeFirstNearBlock80Head0Split

theorem nearEightLargeFirstNearBlock80Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 2721148123422585257983 (extendProducts ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 2721148123422585257983 (extendProducts ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock80Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 2721148123422585257983 (extendProducts ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 2721148123422585257983 (extendProducts ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock80Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 2721148123422585257983 (extendProducts ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 2721148123422585257983 (extendProducts ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock80Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 2721148123422585257983 (extendProducts ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock80Head1SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstNearBlock80Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock80Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock80Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock80Head1SplitS0Split)

theorem nearEightLargeFirstNearBlock80Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 3011361496229313396223 (extendProducts ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 2450808588881491496767 3011361496229313396223 (extendProducts ([177917354031751407391,342821937246779184127,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
