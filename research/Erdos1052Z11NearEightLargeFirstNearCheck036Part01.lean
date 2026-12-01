import Erdos1052Z11NearEightLargeFirstNearCheck036Part00
import Erdos1052Z11NearEightLargeFirstNearCheck035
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

theorem nearEightLargeFirstNearBlock57Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock57Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock57Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1994594657339799240703, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock57Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock57Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock57Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock57Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock57Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock57Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstNearBlock57Head0SplitS6
    (nearEightLargeFirstNearBlock57Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock57Head0 :
    ((squareFirstNearHeads57.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads57.drop 0).take 1 = [(117845041088275939327, 1994594657339799240703, 4633559988187553595391)])
    nearEightLargeFirstNearBlock57Head0Split

theorem nearEightLargeFirstNearBlock57Tail :
    (squareFirstNearHeads57.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock57 :
    squareFirstNearHeads57.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock57Head0
    (nearEightLargeFirstNearBlock57Tail)

theorem nearEightLargeFirstNearBlock58Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock58Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock58Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock58Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock58Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock58Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock58Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
