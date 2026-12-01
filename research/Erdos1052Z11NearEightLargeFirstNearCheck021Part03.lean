import Erdos1052Z11NearEightLargeFirstNearCheck021Part00
import Erdos1052Z11NearEightLargeFirstNearCheck021Part01
import Erdos1052Z11NearEightLargeFirstNearCheck021Part02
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

theorem nearEightLargeFirstNearBlock35Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 10884592478940280645777 ([117845041088275939327,1534538522631621049663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 10884592478940280645777 ([117845041088275939327,1534538522631621049663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock35Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 10884592478940280645777 ([117845041088275939327,1534538522631621049663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 10884592478940280645777 ([117845041088275939327,1534538522631621049663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock35Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1534538522631621049663, 10884592478940280645777) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock35Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 5) nearEightLargeFirstNearBlock35Head1SplitS1
    (nearEightLargeFirstNearBlock35Head1SplitTail))

theorem nearEightLargeFirstNearBlock35Head1 :
    ((squareFirstNearHeads35.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads35.drop 1).take 1 = [(117845041088275939327, 1534538522631621049663, 10884592478940280645777)])
    nearEightLargeFirstNearBlock35Head1Split

theorem nearEightLargeFirstNearBlock35Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock35Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock35Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock35Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1534538522631621049663, 10953302443211727306751) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock35Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstNearBlock35Head2SplitS1
    (nearEightLargeFirstNearBlock35Head2SplitTail))

theorem nearEightLargeFirstNearBlock35Head2 :
    ((squareFirstNearHeads35.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads35.drop 2).take 1 = [(117845041088275939327, 1534538522631621049663, 10953302443211727306751)])
    nearEightLargeFirstNearBlock35Head2Split

theorem nearEightLargeFirstNearBlock35Head3 :
    ((squareFirstNearHeads35.drop 3).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock35Head4 :
    ((squareFirstNearHeads35.drop 5).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock35Tail :
    (squareFirstNearHeads35.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock35 :
    squareFirstNearHeads35.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock35Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock35Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock35Head2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock35Head3
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock35Head4
    (nearEightLargeFirstNearBlock35Tail)))))

theorem nearEightLargeFirstNearBlock36Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
