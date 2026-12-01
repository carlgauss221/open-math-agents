import Erdos1052Z11NearEightLargeFirstNearCheck039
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

theorem nearEightLargeFirstNearBlock65Head4SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head4SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head4SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2721148123422585257983, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock65Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock65Head4SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock65Head4SplitS2
    (nearEightLargeFirstNearBlock65Head4SplitTail)))

theorem nearEightLargeFirstNearBlock65Head4 :
    ((squareFirstNearHeads65.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads65.drop 7).take 1 = [(117845041088275939327, 2721148123422585257983, 4633559988187553595391)])
    nearEightLargeFirstNearBlock65Head4Split

theorem nearEightLargeFirstNearBlock65Tail :
    (squareFirstNearHeads65.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65 :
    squareFirstNearHeads65.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock65Head0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock65Head1
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock65Head2
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock65Head3
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock65Head4
    (nearEightLargeFirstNearBlock65Tail)))))

theorem nearEightLargeFirstNearBlock66Head0 :
    ((squareFirstNearHeads66.drop 0).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock66Head1 :
    ((squareFirstNearHeads66.drop 2).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock66Head2 :
    ((squareFirstNearHeads66.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
