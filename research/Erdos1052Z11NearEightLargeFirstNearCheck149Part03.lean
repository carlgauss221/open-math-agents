import Erdos1052Z11NearEightLargeFirstNearCheck149Part00
import Erdos1052Z11NearEightLargeFirstNearCheck149Part01
import Erdos1052Z11NearEightLargeFirstNearCheck149Part02
import Erdos1052Z11NearEightLargeFirstNearCheck148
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

theorem nearEightLargeFirstNearBlock234Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock234Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock234Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 ([342821937246779184127,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock234Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 383634630657928331263, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock234Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock234Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock234Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock234Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock234Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock234Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock234Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock234Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 3) nearEightLargeFirstNearBlock234Head0SplitS8
    (all_of_parent_slice (i := 11) (k := 3) nearEightLargeFirstNearBlock234Head0SplitS9
    (nearEightLargeFirstNearBlock234Head0SplitTail))))))))))

theorem nearEightLargeFirstNearBlock234Head0 :
    ((squareFirstNearHeads234.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads234.drop 0).take 1 = [(342821937246779184127, 383634630657928331263, 498650091216252698623)])
    nearEightLargeFirstNearBlock234Head0Split

theorem nearEightLargeFirstNearBlock234Tail :
    (squareFirstNearHeads234.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock234 :
    squareFirstNearHeads234.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock234Head0
    (nearEightLargeFirstNearBlock234Tail)

theorem nearEightLargeFirstNearBlock235Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 2).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock235Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 8) nearEightLargeFirstNearBlock235Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock235Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock235Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock235Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock235Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
