import Erdos1052Z11NearEightLargeFirstNearCheck000SplitA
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

theorem nearEightLargeFirstNearBlock0Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 52312028114205820387327 (extendProducts ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 52312028114205820387327 (extendProducts ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock0Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 52312028114205820387327 (extendProducts ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock0Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock0Head0SplitS3SplitT1
    (all_of_parent_slice (i := 9) (k := 4) nearEightLargeFirstNearBlock0Head0SplitS3SplitT2
    (nearEightLargeFirstNearBlock0Head0SplitS3SplitTail)))

theorem nearEightLargeFirstNearBlock0Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [52312028114205820387327])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock0Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock0Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock0Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock0Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 ([111400390403704158943,2721148123422585257983,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock0Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 2721148123422585257983, 18505519322966204489971) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock0Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock0Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock0Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock0Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock0Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstNearBlock0Head0SplitS5
    (nearEightLargeFirstNearBlock0Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock0Head0 :
    ((squareFirstNearHeads0.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads0.drop 0).take 1 = [(111400390403704158943, 2721148123422585257983, 18505519322966204489971)])
    nearEightLargeFirstNearBlock0Head0Split

theorem nearEightLargeFirstNearBlock0Tail :
    (squareFirstNearHeads0.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock0 :
    squareFirstNearHeads0.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock0Head0
    (nearEightLargeFirstNearBlock0Tail)

theorem nearEightLargeFirstNearBlock1Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 30168330516741023596543 (extendProducts ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 30168330516741023596543 (extendProducts ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
