import Erdos1052Z11NearEightLargeSecondFartherCheck023Batch3
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck022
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

theorem nearEightLargeSecondFartherBlock35Head3SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 104485412229994807747, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock35Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock35Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock35Head3SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock35Head3SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock35Head3SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondFartherBlock35Head3SplitS5
    (nearEightLargeSecondFartherBlock35Head3SplitTail))))))

theorem nearEightLargeSecondFartherBlock35Head3 :
    ((squareSecondFartherHeads35.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads35.drop 11).take 1 = [(81018465710462545231, 104485412229994807747, 648147725985517666303)])
    nearEightLargeSecondFartherBlock35Head3Split

theorem nearEightLargeSecondFartherBlock35Tail :
    (squareSecondFartherHeads35.drop 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35 :
    squareSecondFartherHeads35.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeSecondFartherBlock35Head0
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondFartherBlock35Head1
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondFartherBlock35Head2
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondFartherBlock35Head3
    (nearEightLargeSecondFartherBlock35Tail))))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
