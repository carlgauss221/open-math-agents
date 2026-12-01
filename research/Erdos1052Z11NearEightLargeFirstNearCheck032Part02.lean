import Erdos1052Z11NearEightLargeFirstNearCheck032Part00
import Erdos1052Z11NearEightLargeFirstNearCheck032Part01
import Erdos1052Z11NearEightLargeFirstNearCheck031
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

theorem nearEightLargeFirstNearBlock51Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock51Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock51Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock51Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1729323243444820508671, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock51Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock51Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock51Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock51Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock51Head1SplitS4
    (nearEightLargeFirstNearBlock51Head1SplitTail)))))

theorem nearEightLargeFirstNearBlock51Head1 :
    ((squareFirstNearHeads51.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads51.drop 1).take 1 = [(117845041088275939327, 1729323243444820508671, 8439961874473915773151)])
    nearEightLargeFirstNearBlock51Head1Split

theorem nearEightLargeFirstNearBlock51Tail :
    (squareFirstNearHeads51.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock51 :
    squareFirstNearHeads51.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock51Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock51Head1
    (nearEightLargeFirstNearBlock51Tail))

theorem nearEightLargeFirstNearBlock52Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock52Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 6).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock52Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock52Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock52Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock52Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock52Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock52Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock52Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock52Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock52Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355525965987071 ([117845041088275939327,1729323243444820508671,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock52Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1729323243444820508671, 9803234355525965987071) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock52Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstNearBlock52Head0SplitS1
    (nearEightLargeFirstNearBlock52Head0SplitTail))

theorem nearEightLargeFirstNearBlock52Head0 :
    ((squareFirstNearHeads52.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads52.drop 0).take 1 = [(117845041088275939327, 1729323243444820508671, 9803234355525965987071)])
    nearEightLargeFirstNearBlock52Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
