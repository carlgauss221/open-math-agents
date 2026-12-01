import Erdos1052Z11NearEightLargeFirstNearCheck035Part00
import Erdos1052Z11NearEightLargeFirstNearCheck035Part01
import Erdos1052Z11NearEightLargeFirstNearCheck035Part02
import Erdos1052Z11NearEightLargeFirstNearCheck035Part03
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

theorem nearEightLargeFirstNearBlock57Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock57Head0SplitS1SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 11).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock57Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock57Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock57Head0SplitS1SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock57Head0SplitS1SplitT1
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock57Head0SplitS1SplitT2
    (all_of_parent_slice (i := 11) (k := 3) nearEightLargeFirstNearBlock57Head0SplitS1SplitT3
    (nearEightLargeFirstNearBlock57Head0SplitS1SplitTail))))

theorem nearEightLargeFirstNearBlock57Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock57Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock57Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 9803234355525965987071 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 9803234355525965987071 (extendProducts ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
