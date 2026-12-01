import Erdos1052Z11NearEightLargeFirstNearCheck010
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

theorem nearEightLargeFirstNearBlock15Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 4633559988187553595391, 10884592478940280645777) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock15Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock15Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock15Head1SplitS2
    (nearEightLargeFirstNearBlock15Head1SplitTail)))

theorem nearEightLargeFirstNearBlock15Head1 :
    ((squareFirstNearHeads15.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads15.drop 1).take 1 = [(111400390403704158943, 4633559988187553595391, 10884592478940280645777)])
    nearEightLargeFirstNearBlock15Head1Split

theorem nearEightLargeFirstNearBlock15Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10953302443211727306751 ([111400390403704158943,4633559988187553595391,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10953302443211727306751 ([111400390403704158943,4633559988187553595391,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10953302443211727306751 ([111400390403704158943,4633559988187553595391,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10953302443211727306751 ([111400390403704158943,4633559988187553595391,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10953302443211727306751 ([111400390403704158943,4633559988187553595391,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10953302443211727306751 ([111400390403704158943,4633559988187553595391,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 4633559988187553595391, 10953302443211727306751) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock15Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock15Head2SplitS1
    (nearEightLargeFirstNearBlock15Head2SplitTail))

theorem nearEightLargeFirstNearBlock15Head2 :
    ((squareFirstNearHeads15.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads15.drop 2).take 1 = [(111400390403704158943, 4633559988187553595391, 10953302443211727306751)])
    nearEightLargeFirstNearBlock15Head2Split

theorem nearEightLargeFirstNearBlock15Tail :
    (squareFirstNearHeads15.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15 :
    squareFirstNearHeads15.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock15Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock15Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock15Head2
    (nearEightLargeFirstNearBlock15Tail)))

theorem nearEightLargeFirstNearBlock16Head0 :
    ((squareFirstNearHeads16.drop 0).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
