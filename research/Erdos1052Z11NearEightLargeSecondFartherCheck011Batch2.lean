import Erdos1052Z11NearEightLargeSecondFartherCheck011Batch1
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

theorem nearEightLargeSecondFartherBlock17Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock17Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock17Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock17Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 117845041088275939327, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock17Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock17Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock17Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock17Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock17Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock17Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock17Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeSecondFartherBlock17Head0SplitS7
    (all_of_parent_slice (i := 11) (k := 3) nearEightLargeSecondFartherBlock17Head0SplitS8
    (nearEightLargeSecondFartherBlock17Head0SplitTail)))))))))

theorem nearEightLargeSecondFartherBlock17Head0 :
    ((squareSecondFartherHeads17.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads17.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 935394667426513682431)])
    nearEightLargeSecondFartherBlock17Head0Split

theorem nearEightLargeSecondFartherBlock17Tail :
    (squareSecondFartherHeads17.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock17 :
    squareSecondFartherHeads17.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock17Head0
    (nearEightLargeSecondFartherBlock17Tail)

theorem nearEightLargeSecondFartherBlock18Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock18Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock18Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 3).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock18Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock18Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock18Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeSecondFartherBlock18Head0SplitS1SplitT1
    (nearEightLargeSecondFartherBlock18Head0SplitS1SplitTail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
