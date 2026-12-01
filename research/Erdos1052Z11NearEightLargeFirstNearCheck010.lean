import Erdos1052Z11NearEightLargeFirstNearCheck010Part00
import Erdos1052Z11NearEightLargeFirstNearCheck010Part01
import Erdos1052Z11NearEightLargeFirstNearCheck010Part02
import Erdos1052Z11NearEightLargeFirstNearCheck010Part03
import Erdos1052Z11NearEightLargeFirstNearCheck009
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

theorem nearEightLargeFirstNearBlock15Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 4633559988187553595391, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock15Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock15Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock15Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock15Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock15Head0SplitS4
    (nearEightLargeFirstNearBlock15Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock15Head0 :
    ((squareFirstNearHeads15.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads15.drop 0).take 1 = [(111400390403704158943, 4633559988187553595391, 9803234355530954362111)])
    nearEightLargeFirstNearBlock15Head0Split

theorem nearEightLargeFirstNearBlock15Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 10953302443211727306751 (extendProducts ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 10953302443211727306751 (extendProducts ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 10953302443211727306751 (extendProducts ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 10953302443211727306751 (extendProducts ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 10953302443211727306751 (extendProducts ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 10953302443211727306751 (extendProducts ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 10953302443211727306751 (extendProducts ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock15Head1SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock15Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock15Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock15Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 10884592478940280645777 ([111400390403704158943,4633559988187553595391,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [10953302443211727306751])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock15Head1SplitS0Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
