import Erdos1052Z11NearEightLargeSecondFartherCheck029Batch3
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck028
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

theorem nearEightLargeSecondFartherBlock46Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 942757631008264484863 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock46Head0SplitS4SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeSecondFartherBlock46Head0SplitS4SplitT1
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondFartherBlock46Head0SplitS4SplitT2
    (nearEightLargeSecondFartherBlock46Head0SplitS4SplitTail)))

theorem nearEightLargeSecondFartherBlock46Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock46Head0SplitS4Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
