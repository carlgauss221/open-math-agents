import Erdos1052Z11NearEightLargeFirstNearCheck009Part00
import Erdos1052Z11NearEightLargeFirstNearCheck009Part01
import Erdos1052Z11NearEightLargeFirstNearCheck009Part02
import Erdos1052Z11NearEightLargeFirstNearCheck008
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

theorem nearEightLargeFirstNearBlock13Head3SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 6586324892829310687651 ([111400390403704158943,4633559988187553595391,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 6586324892829310687651 ([111400390403704158943,4633559988187553595391,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock13Head3SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 6586324892829310687651 ([111400390403704158943,4633559988187553595391,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 6586324892829310687651 ([111400390403704158943,4633559988187553595391,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock13Head3SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 6586324892829310687651 ([111400390403704158943,4633559988187553595391,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 6586324892829310687651 ([111400390403704158943,4633559988187553595391,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock13Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 4633559988187553595391, 6586324892829310687651) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock13Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock13Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock13Head3SplitS2
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock13Head3SplitS3
    (nearEightLargeFirstNearBlock13Head3SplitTail))))

theorem nearEightLargeFirstNearBlock13Head3 :
    ((squareFirstNearHeads13.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads13.drop 7).take 1 = [(111400390403704158943, 4633559988187553595391, 6586324892829310687651)])
    nearEightLargeFirstNearBlock13Head3Split

theorem nearEightLargeFirstNearBlock13Tail :
    (squareFirstNearHeads13.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock13 :
    squareFirstNearHeads13.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock13Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock13Head1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock13Head2
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock13Head3
    (nearEightLargeFirstNearBlock13Tail))))

theorem nearEightLargeFirstNearBlock14Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock14Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock14Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock14Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock14Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock14Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock14Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock14Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock14Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock14Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 8439961874473915773151 ([111400390403704158943,4633559988187553595391,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock14Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
