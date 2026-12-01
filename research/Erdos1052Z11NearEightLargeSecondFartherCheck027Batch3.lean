import Erdos1052Z11NearEightLargeSecondFartherCheck027Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck026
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

theorem nearEightLargeSecondFartherBlock42Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 1149339649797187947661 (extendProducts ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock42Head0SplitS6SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock42Head0SplitS6SplitT1
    (nearEightLargeSecondFartherBlock42Head0SplitS6SplitTail))

theorem nearEightLargeSecondFartherBlock42Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock42Head0SplitS6Split)

theorem nearEightLargeSecondFartherBlock42Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock42Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 117845041088275939327, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock42Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondFartherBlock42Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock42Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock42Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondFartherBlock42Head0SplitS4
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondFartherBlock42Head0SplitS5
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondFartherBlock42Head0SplitS6
    (nearEightLargeSecondFartherBlock42Head0SplitTail)))))))

theorem nearEightLargeSecondFartherBlock42Head0 :
    ((squareSecondFartherHeads42.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads42.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 574669824898593973831)])
    nearEightLargeSecondFartherBlock42Head0Split

theorem nearEightLargeSecondFartherBlock42Tail :
    (squareSecondFartherHeads42.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock42 :
    squareSecondFartherHeads42.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock42Head0
    (nearEightLargeSecondFartherBlock42Tail)

theorem nearEightLargeSecondFartherBlock43Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 891203123142730227457 (extendProducts ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 891203123142730227457 (extendProducts ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock43Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 891203123142730227457 (extendProducts ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 891203123142730227457 (extendProducts ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock43Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 891203123142730227457 (extendProducts ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 891203123142730227457 (extendProducts ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock43Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 891203123142730227457 (extendProducts ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock43Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock43Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock43Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock43Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [891203123142730227457])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock43Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
