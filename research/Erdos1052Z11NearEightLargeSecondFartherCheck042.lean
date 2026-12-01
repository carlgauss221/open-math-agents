import Erdos1052Z11NearEightLargeSecondFartherCheck042Batch3
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck041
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

theorem nearEightLargeSecondFartherBlock65Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (117845041088275939327, 202913604079687311403, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock65Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock65Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock65Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock65Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock65Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondFartherBlock65Head0SplitS5
    (nearEightLargeSecondFartherBlock65Head0SplitTail))))))

theorem nearEightLargeSecondFartherBlock65Head0 :
    ((squareSecondFartherHeads65.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads65.drop 0).take 1 = [(117845041088275939327, 202913604079687311403, 222800780807521697791)])
    nearEightLargeSecondFartherBlock65Head0Split

theorem nearEightLargeSecondFartherBlock65Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
