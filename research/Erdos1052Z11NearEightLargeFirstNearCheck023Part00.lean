import Erdos1052Z11NearEightLargeFirstNearCheck022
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

theorem nearEightLargeFirstNearBlock37Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 30168330516741023596543 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 30168330516741023596543 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock37Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 30168330516741023596543 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 30168330516741023596543 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock37Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 30168330516741023596543 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstNearBlock37Head0SplitS4SplitT0
    (nearEightLargeFirstNearBlock37Head0SplitS4SplitTail)

theorem nearEightLargeFirstNearBlock37Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [30168330516741023596543])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock37Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock37Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock37Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock37Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1545350439897193424527, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock37Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock37Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock37Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock37Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock37Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock37Head0SplitS5
    (nearEightLargeFirstNearBlock37Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock37Head0 :
    ((squareFirstNearHeads37.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads37.drop 0).take 1 = [(117845041088275939327, 1545350439897193424527, 4633559988187553595391)])
    nearEightLargeFirstNearBlock37Head0Split

theorem nearEightLargeFirstNearBlock37Tail :
    (squareFirstNearHeads37.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock37 :
    squareFirstNearHeads37.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock37Head0
    (nearEightLargeFirstNearBlock37Tail)

theorem nearEightLargeFirstNearBlock38Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 5).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock38Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock38Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstNearBlock38Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock38Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock38Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock38Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
