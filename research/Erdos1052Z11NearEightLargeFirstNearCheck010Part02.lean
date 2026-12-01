import Erdos1052Z11NearEightLargeFirstNearCheck010Part00
import Erdos1052Z11NearEightLargeFirstNearCheck010Part01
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

theorem nearEightLargeFirstNearBlock14Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock14Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock14Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 4633559988187553595391, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock14Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock14Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock14Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock14Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock14Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock14Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock14Head0SplitS6
    (nearEightLargeFirstNearBlock14Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock14Head0 :
    ((squareFirstNearHeads14.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads14.drop 0).take 1 = [(111400390403704158943, 4633559988187553595391, 8439961874473915773151)])
    nearEightLargeFirstNearBlock14Head0Split

theorem nearEightLargeFirstNearBlock14Tail :
    (squareFirstNearHeads14.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock14 :
    squareFirstNearHeads14.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock14Head0
    (nearEightLargeFirstNearBlock14Tail)

theorem nearEightLargeFirstNearBlock15Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock15Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock15Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeFirstNearBlock15Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock15Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock15Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [10884592478940280645777])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock15Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock15Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 10953302443211727306751 (extendProducts ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 9803234355530954362111 10953302443211727306751 (extendProducts ([111400390403704158943,4633559988187553595391,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
