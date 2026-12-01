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

theorem nearEightLargeFirstNearBlock91Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1729323243444820508671 ([177917354031751407391,383634630657928331263,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1729323243444820508671 ([177917354031751407391,383634630657928331263,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock91Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1729323243444820508671 ([177917354031751407391,383634630657928331263,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1729323243444820508671 ([177917354031751407391,383634630657928331263,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock91Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1729323243444820508671 ([177917354031751407391,383634630657928331263,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1729323243444820508671 ([177917354031751407391,383634630657928331263,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock91Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 383634630657928331263, 1729323243444820508671) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock91Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock91Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock91Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock91Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock91Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock91Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock91Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstNearBlock91Head0SplitS7
    (nearEightLargeFirstNearBlock91Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock91Head0 :
    ((squareFirstNearHeads91.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads91.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 1729323243444820508671)])
    nearEightLargeFirstNearBlock91Head0Split

theorem nearEightLargeFirstNearBlock91Tail :
    (squareFirstNearHeads91.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock91 :
    squareFirstNearHeads91.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock91Head0
    (nearEightLargeFirstNearBlock91Tail)

theorem nearEightLargeFirstNearBlock92Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock92Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstNearBlock92Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock92Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock92Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [2190080839788595206463])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock92Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock92Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock92Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock92Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock92Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock92Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [2450808588881491496767])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock92Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
