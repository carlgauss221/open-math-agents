import Erdos1052Z11NearEightLargeFirstNearCheck007Part00
import Erdos1052Z11NearEightLargeFirstNearCheck007Part01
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

theorem nearEightLargeFirstNearBlock8Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 18505519322966204489971 ([111400390403704158943,3011361496229313396223,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 18505519322966204489971 ([111400390403704158943,3011361496229313396223,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock8Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 18505519322966204489971 ([111400390403704158943,3011361496229313396223,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 18505519322966204489971 ([111400390403704158943,3011361496229313396223,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock8Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 18505519322966204489971 ([111400390403704158943,3011361496229313396223,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 18505519322966204489971 ([111400390403704158943,3011361496229313396223,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock8Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 3011361496229313396223, 18505519322966204489971) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock8Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock8Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock8Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock8Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock8Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock8Head0SplitS5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock8Head0SplitS6
    (nearEightLargeFirstNearBlock8Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock8Head0 :
    ((squareFirstNearHeads8.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads8.drop 0).take 1 = [(111400390403704158943, 3011361496229313396223, 18505519322966204489971)])
    nearEightLargeFirstNearBlock8Head0Split

theorem nearEightLargeFirstNearBlock8Tail :
    (squareFirstNearHeads8.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock8 :
    squareFirstNearHeads8.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock8Head0
    (nearEightLargeFirstNearBlock8Tail)

theorem nearEightLargeFirstNearBlock9Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 27869410607018449829887 (extendProducts ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 27869410607018449829887 (extendProducts ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock9Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 27869410607018449829887 (extendProducts ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)).drop 3).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 27869410607018449829887 (extendProducts ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock9Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 27869410607018449829887 (extendProducts ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)).drop 7).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 27869410607018449829887 (extendProducts ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock9Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 27869410607018449829887 (extendProducts ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 27869410607018449829887 (extendProducts ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock9Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 27869410607018449829887 (extendProducts ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock9Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock9Head0SplitS0SplitT1
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstNearBlock9Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock9Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock9Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [27869410607018449829887])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock9Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock9Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 30168330516741023596543 (extendProducts ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 30168330516741023596543 (extendProducts ([111400390403704158943,3011361496229313396223,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
