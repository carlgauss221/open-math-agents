import Erdos1052Z11NearEightLargeFirstNearCheck058Part00
import Erdos1052Z11NearEightLargeFirstNearCheck058Part01
import Erdos1052Z11NearEightLargeFirstNearCheck057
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

theorem nearEightLargeFirstNearBlock92Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock92Head1SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock92Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock92Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock92Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [2450808588881491496767])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock92Head1SplitS0Split)

theorem nearEightLargeFirstNearBlock92Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 383634630657928331263, 2190080839788595206463) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock92Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock92Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock92Head1SplitS2
    (nearEightLargeFirstNearBlock92Head1SplitTail)))

theorem nearEightLargeFirstNearBlock92Head1 :
    ((squareFirstNearHeads92.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads92.drop 1).take 1 = [(177917354031751407391, 383634630657928331263, 2190080839788595206463)])
    nearEightLargeFirstNearBlock92Head1Split

theorem nearEightLargeFirstNearBlock92Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2450808588881491496767 ([177917354031751407391,383634630657928331263,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2450808588881491496767 ([177917354031751407391,383634630657928331263,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2450808588881491496767 ([177917354031751407391,383634630657928331263,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2450808588881491496767 ([177917354031751407391,383634630657928331263,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2450808588881491496767 ([177917354031751407391,383634630657928331263,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 2450808588881491496767 ([177917354031751407391,383634630657928331263,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 383634630657928331263, 2450808588881491496767) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock92Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeFirstNearBlock92Head2SplitS1
    (nearEightLargeFirstNearBlock92Head2SplitTail))

theorem nearEightLargeFirstNearBlock92Head2 :
    ((squareFirstNearHeads92.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads92.drop 2).take 1 = [(177917354031751407391, 383634630657928331263, 2450808588881491496767)])
    nearEightLargeFirstNearBlock92Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
