import Erdos1052Z11NearEightLargeSecondFartherCheck012Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck011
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

theorem nearEightLargeSecondFartherBlock18Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 6586324892829310687651 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther) 6586324892829310687651)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 6586324892829310687651 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock18Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 6586324892829310687651 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther) 6586324892829310687651) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock18Head0SplitS6SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondFartherBlock18Head0SplitS6SplitT1
    (nearEightLargeSecondFartherBlock18Head0SplitS6SplitTail))

theorem nearEightLargeSecondFartherBlock18Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1 = [6586324892829310687651])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock18Head0SplitS6Split)

theorem nearEightLargeSecondFartherBlock18Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock18Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock18Head0SplitS9 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock18Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)).drop 17).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock18Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 117845041088275939327, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock18Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock18Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock18Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock18Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock18Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock18Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock18Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock18Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondFartherBlock18Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 8) nearEightLargeSecondFartherBlock18Head0SplitS9
    (nearEightLargeSecondFartherBlock18Head0SplitTail))))))))))

theorem nearEightLargeSecondFartherBlock18Head0 :
    ((squareSecondFartherHeads18.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads18.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 942757631008264484863)])
    nearEightLargeSecondFartherBlock18Head0Split

theorem nearEightLargeSecondFartherBlock18Tail :
    (squareSecondFartherHeads18.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock18 :
    squareSecondFartherHeads18.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock18Head0
    (nearEightLargeSecondFartherBlock18Tail)

theorem nearEightLargeSecondFartherBlock19Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
