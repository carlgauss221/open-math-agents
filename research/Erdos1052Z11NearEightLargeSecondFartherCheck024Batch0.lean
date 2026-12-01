import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondFartherHeads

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

theorem nearEightLargeSecondFartherBlock36Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 891203123142730227457 ([81018465710462545231,104485412229994807747,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 891203123142730227457 ([81018465710462545231,104485412229994807747,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 891203123142730227457 ([81018465710462545231,104485412229994807747,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 891203123142730227457 ([81018465710462545231,104485412229994807747,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 891203123142730227457 ([81018465710462545231,104485412229994807747,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 891203123142730227457 ([81018465710462545231,104485412229994807747,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 891203123142730227457 ([81018465710462545231,104485412229994807747,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 891203123142730227457 ([81018465710462545231,104485412229994807747,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 104485412229994807747, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock36Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 4) nearEightLargeSecondFartherBlock36Head0SplitS1
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondFartherBlock36Head0SplitS2
    (nearEightLargeSecondFartherBlock36Head0SplitTail)))

theorem nearEightLargeSecondFartherBlock36Head0 :
    ((squareSecondFartherHeads36.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads36.drop 0).take 1 = [(81018465710462545231, 104485412229994807747, 891203123142730227457)])
    nearEightLargeSecondFartherBlock36Head0Split

theorem nearEightLargeSecondFartherBlock36Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 104485412229994807747, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock36Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondFartherBlock36Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock36Head1SplitS2
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondFartherBlock36Head1SplitS3
    (nearEightLargeSecondFartherBlock36Head1SplitTail))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
