import Erdos1052Z11NearEightLargeSecondFartherCheck029Batch0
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

theorem nearEightLargeSecondFartherBlock44Tail :
    (squareSecondFartherHeads44.drop 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44 :
    squareSecondFartherHeads44.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock44Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock44Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock44Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock44Head3
    (nearEightLargeSecondFartherBlock44Tail))))

theorem nearEightLargeSecondFartherBlock45Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock45Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock45Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock45Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 117845041088275939327, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock45Head0SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondFartherBlock45Head0SplitS1
    (nearEightLargeSecondFartherBlock45Head0SplitTail))

theorem nearEightLargeSecondFartherBlock45Head0 :
    ((squareSecondFartherHeads45.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads45.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 1197513616878056488663)])
    nearEightLargeSecondFartherBlock45Head0Split

theorem nearEightLargeSecondFartherBlock45Head1 :
    ((squareSecondFartherHeads45.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock45Head2 :
    ((squareSecondFartherHeads45.drop 2).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock45Tail :
    (squareSecondFartherHeads45.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock45 :
    squareSecondFartherHeads45.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock45Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock45Head1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock45Head2
    (nearEightLargeSecondFartherBlock45Tail)))

theorem nearEightLargeSecondFartherBlock46Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
