import Erdos1052Z11NearEightLargeFirstNearCheck034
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

theorem nearEightLargeFirstNearBlock55Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 18505519322966204489971 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 2).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 18505519322966204489971 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock55Head0SplitS5SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 18505519322966204489971 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 18505519322966204489971 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock55Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 18505519322966204489971 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 18505519322966204489971 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock55Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 18505519322966204489971 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock55Head0SplitS5SplitT0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock55Head0SplitS5SplitT1
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstNearBlock55Head0SplitS5SplitT2
    (nearEightLargeFirstNearBlock55Head0SplitS5SplitTail)))

theorem nearEightLargeFirstNearBlock55Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock55Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock55Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 19606468684492554823507 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 19606468684492554823507 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock55Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 19606468684492554823507 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 19606468684492554823507 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock55Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 19606468684492554823507 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 19606468684492554823507 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock55Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 19606468684492554823507 (extendProducts ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock55Head0SplitS6SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock55Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock55Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock55Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1 = [19606468684492554823507])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock55Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock55Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock55Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock55Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock55Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1994594657339799240703, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock55Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock55Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock55Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock55Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock55Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock55Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock55Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock55Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeFirstNearBlock55Head0SplitS8
    (nearEightLargeFirstNearBlock55Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock55Head0 :
    ((squareFirstNearHeads55.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads55.drop 0).take 1 = [(117845041088275939327, 1994594657339799240703, 3011361496229313396223)])
    nearEightLargeFirstNearBlock55Head0Split

theorem nearEightLargeFirstNearBlock55Tail :
    (squareFirstNearHeads55.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock55 :
    squareFirstNearHeads55.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock55Head0
    (nearEightLargeFirstNearBlock55Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
