import Erdos1052Z11NearEightLargeFirstNearCheck020Part00
import Erdos1052Z11NearEightLargeFirstNearCheck019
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

theorem nearEightLargeFirstNearBlock32Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 30168330516741023596543 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 30168330516741023596543 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 30168330516741023596543 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 30168330516741023596543 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 30168330516741023596543 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock32Head0SplitS4SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock32Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock32Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock32Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [30168330516741023596543])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock32Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock32Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstNearBlock32Head0SplitS5SplitT0
    (nearEightLargeFirstNearBlock32Head0SplitS5SplitTail)

theorem nearEightLargeFirstNearBlock32Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [39212932150208625594367])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock32Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock32Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1534538522631621049663, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock32Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock32Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock32Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock32Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock32Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock32Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock32Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstNearBlock32Head0SplitS7
    (nearEightLargeFirstNearBlock32Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock32Head0 :
    ((squareFirstNearHeads32.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads32.drop 0).take 1 = [(117845041088275939327, 1534538522631621049663, 4633559988187553595391)])
    nearEightLargeFirstNearBlock32Head0Split

theorem nearEightLargeFirstNearBlock32Tail :
    (squareFirstNearHeads32.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32 :
    squareFirstNearHeads32.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock32Head0
    (nearEightLargeFirstNearBlock32Tail)

theorem nearEightLargeFirstNearBlock33Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 6586324892829310687651 9803234355525965987071 (extendProducts ([117845041088275939327,1534538522631621049663,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 6586324892829310687651 9803234355525965987071 (extendProducts ([117845041088275939327,1534538522631621049663,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
