import Erdos1052Z11NearEightLargeFirstNearCheck099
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

theorem nearEightLargeFirstNearBlock157Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 1994594657339799240703 (extendProducts ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 2).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 1994594657339799240703 (extendProducts ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock157Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 1994594657339799240703 (extendProducts ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 1994594657339799240703 (extendProducts ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock157Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 1994594657339799240703 (extendProducts ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock157Head0SplitS5SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock157Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock157Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock157Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock157Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock157Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock157Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock157Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 12).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock157Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock157Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 342821937246779184127, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock157Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock157Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock157Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock157Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock157Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock157Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock157Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock157Head0SplitS7
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock157Head0SplitS8
    (nearEightLargeFirstNearBlock157Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock157Head0 :
    ((squareFirstNearHeads157.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads157.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 842465452428012702013)])
    nearEightLargeFirstNearBlock157Head0Split

theorem nearEightLargeFirstNearBlock157Tail :
    (squareFirstNearHeads157.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock157 :
    squareFirstNearHeads157.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock157Head0
    (nearEightLargeFirstNearBlock157Tail)

theorem nearEightLargeFirstNearBlock158Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 1534538522631621049663 (extendProducts ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 1534538522631621049663 (extendProducts ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock158Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 1534538522631621049663 (extendProducts ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 1534538522631621049663 (extendProducts ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock158Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 1534538522631621049663 (extendProducts ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 1534538522631621049663 (extendProducts ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock158Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 1534538522631621049663 (extendProducts ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock158Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock158Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock158Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock158Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock158Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
