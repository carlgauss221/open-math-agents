import Erdos1052Z11NearEightLargeSecondFartherCheck024Batch0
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

theorem nearEightLargeSecondFartherBlock36Head1 :
    ((squareSecondFartherHeads36.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads36.drop 1).take 1 = [(81018465710462545231, 104485412229994807747, 921302829984080986111)])
    nearEightLargeSecondFartherBlock36Head1Split

theorem nearEightLargeSecondFartherBlock36Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 104485412229994807747, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock36Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock36Head2SplitS1
    (nearEightLargeSecondFartherBlock36Head2SplitTail))

theorem nearEightLargeSecondFartherBlock36Head2 :
    ((squareSecondFartherHeads36.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads36.drop 2).take 1 = [(81018465710462545231, 104485412229994807747, 942757631008264484863)])
    nearEightLargeSecondFartherBlock36Head2Split

theorem nearEightLargeSecondFartherBlock36Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head3SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 104485412229994807747, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock36Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock36Head3SplitS1
    (nearEightLargeSecondFartherBlock36Head3SplitTail))

theorem nearEightLargeSecondFartherBlock36Head3 :
    ((squareSecondFartherHeads36.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads36.drop 3).take 1 = [(81018465710462545231, 104485412229994807747, 1371287748987116736511)])
    nearEightLargeSecondFartherBlock36Head3Split

theorem nearEightLargeSecondFartherBlock36Head4 :
    ((squareSecondFartherHeads36.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
