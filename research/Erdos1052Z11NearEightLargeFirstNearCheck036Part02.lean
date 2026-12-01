import Erdos1052Z11NearEightLargeFirstNearCheck036Part00
import Erdos1052Z11NearEightLargeFirstNearCheck036Part01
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

theorem nearEightLargeFirstNearBlock58Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 ([117845041088275939327,1994594657339799240703,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1994594657339799240703, 6586324892829310687651) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock58Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock58Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock58Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock58Head0SplitS3
    (nearEightLargeFirstNearBlock58Head0SplitTail))))

theorem nearEightLargeFirstNearBlock58Head0 :
    ((squareFirstNearHeads58.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads58.drop 0).take 1 = [(117845041088275939327, 1994594657339799240703, 6586324892829310687651)])
    nearEightLargeFirstNearBlock58Head0Split

theorem nearEightLargeFirstNearBlock58Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 ([117845041088275939327,1994594657339799240703,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1994594657339799240703, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock58Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock58Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock58Head1SplitS2
    (nearEightLargeFirstNearBlock58Head1SplitTail)))

theorem nearEightLargeFirstNearBlock58Head1 :
    ((squareFirstNearHeads58.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads58.drop 1).take 1 = [(117845041088275939327, 1994594657339799240703, 8439961874473915773151)])
    nearEightLargeFirstNearBlock58Head1Split

theorem nearEightLargeFirstNearBlock58Head2 :
    ((squareFirstNearHeads58.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
