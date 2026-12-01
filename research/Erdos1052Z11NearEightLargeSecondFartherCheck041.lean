import Erdos1052Z11NearEightLargeSecondFartherCheck041Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck040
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

theorem nearEightLargeSecondFartherBlock63Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock63Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (117845041088275939327, 177917354031751407391, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock63Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock63Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock63Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock63Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock63Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock63Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock63Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeSecondFartherBlock63Head0SplitS7
    (nearEightLargeSecondFartherBlock63Head0SplitTail))))))))

theorem nearEightLargeSecondFartherBlock63Head0 :
    ((squareSecondFartherHeads63.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads63.drop 0).take 1 = [(117845041088275939327, 177917354031751407391, 222800780807521697791)])
    nearEightLargeSecondFartherBlock63Head0Split

theorem nearEightLargeSecondFartherBlock63Tail :
    (squareSecondFartherHeads63.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock63 :
    squareSecondFartherHeads63.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock63Head0
    (nearEightLargeSecondFartherBlock63Tail)

theorem nearEightLargeSecondFartherBlock64Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
