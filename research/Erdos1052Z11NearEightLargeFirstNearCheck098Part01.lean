import Erdos1052Z11NearEightLargeFirstNearCheck098Part00
import Erdos1052Z11NearEightLargeFirstNearCheck096
import Erdos1052Z11NearEightLargeFirstNearCheck097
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

theorem nearEightLargeFirstNearBlock154Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 16).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock154Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 342821937246779184127, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock154Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock154Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock154Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock154Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock154Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock154Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock154Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstNearBlock154Head0SplitS7
    (all_of_parent_slice (i := 13) (k := 1) nearEightLargeFirstNearBlock154Head0SplitS8
    (all_of_parent_slice (i := 14) (k := 1) nearEightLargeFirstNearBlock154Head0SplitS9
    (all_of_parent_slice (i := 15) (k := 1) nearEightLargeFirstNearBlock154Head0SplitS10
    (nearEightLargeFirstNearBlock154Head0SplitTail)))))))))))

theorem nearEightLargeFirstNearBlock154Head0 :
    ((squareFirstNearHeads154.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads154.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 498650091216252698623)])
    nearEightLargeFirstNearBlock154Head0Split

theorem nearEightLargeFirstNearBlock154Tail :
    (squareFirstNearHeads154.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock154 :
    squareFirstNearHeads154.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock154Head0
    (nearEightLargeFirstNearBlock154Tail)

theorem nearEightLargeFirstNearBlock155Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 6586324892829310687651 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 6586324892829310687651 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock155Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 6586324892829310687651 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 6586324892829310687651 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock155Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 6586324892829310687651 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 6586324892829310687651 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock155Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 6586324892829310687651 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock155Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstNearBlock155Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock155Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock155Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [6586324892829310687651])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock155Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock155Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock155Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 2).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock155Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock155Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock155Head0SplitS1SplitT0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock155Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock155Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock155Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock155Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock155Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
