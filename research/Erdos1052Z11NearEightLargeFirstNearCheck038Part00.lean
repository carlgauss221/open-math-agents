import Erdos1052Z11NearEightLargeFirstNearCheck037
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

theorem nearEightLargeFirstNearBlock62Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock62Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock62Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock62Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock62Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock62Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock62Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2190080839788595206463, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock62Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock62Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock62Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock62Head0SplitS3
    (nearEightLargeFirstNearBlock62Head0SplitTail))))

theorem nearEightLargeFirstNearBlock62Head0 :
    ((squareFirstNearHeads62.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads62.drop 0).take 1 = [(117845041088275939327, 2190080839788595206463, 4633559988187553595391)])
    nearEightLargeFirstNearBlock62Head0Split

theorem nearEightLargeFirstNearBlock62Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock62Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock62Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock62Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2190080839788595206463, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock62Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstNearBlock62Head1SplitS1
    (nearEightLargeFirstNearBlock62Head1SplitTail))

theorem nearEightLargeFirstNearBlock62Head1 :
    ((squareFirstNearHeads62.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads62.drop 1).take 1 = [(117845041088275939327, 2190080839788595206463, 8439961874473915773151)])
    nearEightLargeFirstNearBlock62Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
