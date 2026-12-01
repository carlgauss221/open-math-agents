import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck013
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondNearHeads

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

theorem nearEightLargeSecondNearBlock24Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 10970302006087645134847 (extendProducts ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 2).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 10970302006087645134847 (extendProducts ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock24Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 10970302006087645134847 (extendProducts ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 10970302006087645134847 (extendProducts ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock24Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 10970302006087645134847 (extendProducts ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock24Head0SplitS4SplitT0
    (all_of_parent_slice (i := 2) (k := 9) nearEightLargeSecondNearBlock24Head0SplitS4SplitT1
    (nearEightLargeSecondNearBlock24Head0SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock24Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [10970302006087645134847])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock24Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock24Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock24Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock24Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 ([117845041088275939327,1729323243444820508671,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock24Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1729323243444820508671, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock24Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock24Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock24Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock24Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock24Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock24Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeSecondNearBlock24Head0SplitS6
    (nearEightLargeSecondNearBlock24Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock24Head0 :
    ((squareSecondNearHeads24.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads24.drop 0).take 1 = [(117845041088275939327, 1729323243444820508671, 4633559988187553595391)])
    nearEightLargeSecondNearBlock24Head0Split

theorem nearEightLargeSecondNearBlock24Tail :
    (squareSecondNearHeads24.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock24 :
    squareSecondNearHeads24.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock24Head0
    (nearEightLargeSecondNearBlock24Tail)

theorem nearEightLargeSecondNearBlock25Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1729323243444820508671,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1729323243444820508671,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock25Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1729323243444820508671,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1729323243444820508671,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock25Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1729323243444820508671,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1729323243444820508671,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock25Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1729323243444820508671,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock25Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock25Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock25Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock25Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 6586324892829310687651 ([117845041088275939327,1729323243444820508671,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 6586324892829310687651 ([117845041088275939327,1729323243444820508671,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 6586324892829310687651 ([117845041088275939327,1729323243444820508671,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock25Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
