import Erdos1052Z11NearEightLargeFirstNearCheck100Part00
import Erdos1052Z11NearEightLargeFirstNearCheck100Part01
import Erdos1052Z11NearEightLargeFirstNearCheck100Part02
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

theorem nearEightLargeFirstNearBlock158Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock158Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 921302829984080986111 ([222800780807521697791,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock158Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 342821937246779184127, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock158Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock158Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock158Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock158Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock158Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock158Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock158Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock158Head0SplitS7
    (nearEightLargeFirstNearBlock158Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock158Head0 :
    ((squareFirstNearHeads158.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads158.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 921302829984080986111)])
    nearEightLargeFirstNearBlock158Head0Split

theorem nearEightLargeFirstNearBlock158Tail :
    (squareFirstNearHeads158.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock158 :
    squareFirstNearHeads158.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock158Head0
    (nearEightLargeFirstNearBlock158Tail)

theorem nearEightLargeFirstNearBlock159Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock159Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock159Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 5).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock159Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock159Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock159Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock159Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstNearBlock159Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock159Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock159Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1197513616878056488663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock159Head0SplitS0Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
