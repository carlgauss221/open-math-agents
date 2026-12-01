import Erdos1052Z11NearEightLargeFirstNearCheck035Part00
import Erdos1052Z11NearEightLargeFirstNearCheck035Part01
import Erdos1052Z11NearEightLargeFirstNearCheck035Part02
import Erdos1052Z11NearEightLargeFirstNearCheck034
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

theorem nearEightLargeFirstNearBlock56Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock56Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock56Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock56Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1994594657339799240703, 4380161736887551497871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock56Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock56Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock56Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock56Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock56Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock56Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstNearBlock56Head0SplitS6
    (nearEightLargeFirstNearBlock56Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock56Head0 :
    ((squareFirstNearHeads56.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads56.drop 0).take 1 = [(117845041088275939327, 1994594657339799240703, 4380161736887551497871)])
    nearEightLargeFirstNearBlock56Head0Split

theorem nearEightLargeFirstNearBlock56Tail :
    (squareFirstNearHeads56.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock56 :
    squareFirstNearHeads56.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock56Head0
    (nearEightLargeFirstNearBlock56Tail)

theorem nearEightLargeFirstNearBlock57Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 6586324892829310687651 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 6586324892829310687651 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock57Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 6586324892829310687651 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 6).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 6586324892829310687651 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock57Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 6586324892829310687651 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 6586324892829310687651 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock57Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 6586324892829310687651 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock57Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock57Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock57Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock57Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [6586324892829310687651])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock57Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock57Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock57Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
