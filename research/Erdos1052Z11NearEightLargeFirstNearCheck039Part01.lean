import Erdos1052Z11NearEightLargeFirstNearCheck039Part00
import Erdos1052Z11NearEightLargeFirstNearCheck038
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

theorem nearEightLargeFirstNearBlock64Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4633559988187553595391 ([117845041088275939327,2450808588881491496767,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4633559988187553595391 ([117845041088275939327,2450808588881491496767,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4633559988187553595391 ([117845041088275939327,2450808588881491496767,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4633559988187553595391 ([117845041088275939327,2450808588881491496767,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4633559988187553595391 ([117845041088275939327,2450808588881491496767,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4633559988187553595391 ([117845041088275939327,2450808588881491496767,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4633559988187553595391 ([117845041088275939327,2450808588881491496767,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4633559988187553595391 ([117845041088275939327,2450808588881491496767,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2450808588881491496767, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock64Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock64Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock64Head2SplitS2
    (nearEightLargeFirstNearBlock64Head2SplitTail)))

theorem nearEightLargeFirstNearBlock64Head2 :
    ((squareFirstNearHeads64.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads64.drop 2).take 1 = [(117845041088275939327, 2450808588881491496767, 4633559988187553595391)])
    nearEightLargeFirstNearBlock64Head2Split

theorem nearEightLargeFirstNearBlock64Tail :
    (squareFirstNearHeads64.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64 :
    squareFirstNearHeads64.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock64Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock64Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock64Head2
    (nearEightLargeFirstNearBlock64Tail)))

theorem nearEightLargeFirstNearBlock65Head0 :
    ((squareFirstNearHeads65.drop 0).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head1 :
    ((squareFirstNearHeads65.drop 2).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
