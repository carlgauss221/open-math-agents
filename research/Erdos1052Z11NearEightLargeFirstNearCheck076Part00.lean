import Erdos1052Z11NearEightLargeFirstNearCheck075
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

theorem nearEightLargeFirstNearBlock121Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock121Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock121Head0SplitS3SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock121Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock121Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock121Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock121Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock121Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock121Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock121Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock121Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock121Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock121Head0SplitS5SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock121Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock121Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock121Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [2190080839788595206463])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock121Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock121Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock121Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock121Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock121Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock121Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 527497616439822516223, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock121Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock121Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock121Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock121Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock121Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock121Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock121Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock121Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeFirstNearBlock121Head0SplitS8
    (nearEightLargeFirstNearBlock121Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock121Head0 :
    ((squareFirstNearHeads121.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads121.drop 0).take 1 = [(177917354031751407391, 527497616439822516223, 921302829984080986111)])
    nearEightLargeFirstNearBlock121Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
