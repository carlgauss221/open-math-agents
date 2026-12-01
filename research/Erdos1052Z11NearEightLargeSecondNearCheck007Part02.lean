import Erdos1052Z11NearEightLargeSecondNearCheck007Part00
import Erdos1052Z11NearEightLargeSecondNearCheck007Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck006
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

theorem nearEightLargeSecondNearBlock13Head0SplitS1SplitT3 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 19606468684492554823507 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 19606468684492554823507 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock13Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 19606468684492554823507 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 19606468684492554823507 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock13Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 19606468684492554823507 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock13Head0SplitS1SplitT0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock13Head0SplitS1SplitT1
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeSecondNearBlock13Head0SplitS1SplitT2
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock13Head0SplitS1SplitT3
    (nearEightLargeSecondNearBlock13Head0SplitS1SplitTail))))

theorem nearEightLargeSecondNearBlock13Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [19606468684492554823507])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock13Head0SplitS1Split)

theorem nearEightLargeSecondNearBlock13Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 27869410607018449829887 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 27869410607018449829887)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 27869410607018449829887 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 27869410607018449829887)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock13Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 27869410607018449829887 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 27869410607018449829887)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 27869410607018449829887 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 27869410607018449829887)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock13Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 27869410607018449829887 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 27869410607018449829887)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 27869410607018449829887 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 27869410607018449829887)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock13Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 27869410607018449829887 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 27869410607018449829887) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock13Head0SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock13Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock13Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock13Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [27869410607018449829887])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock13Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock13Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock13Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock13Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock13Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1545350439897193424527, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock13Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock13Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock13Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock13Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock13Head0SplitS4
    (nearEightLargeSecondNearBlock13Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock13Head0 :
    ((squareSecondNearHeads13.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads13.drop 0).take 1 = [(117845041088275939327, 1545350439897193424527, 4633559988187553595391)])
    nearEightLargeSecondNearBlock13Head0Split

theorem nearEightLargeSecondNearBlock13Tail :
    (squareSecondNearHeads13.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock13 :
    squareSecondNearHeads13.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock13Head0
    (nearEightLargeSecondNearBlock13Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
