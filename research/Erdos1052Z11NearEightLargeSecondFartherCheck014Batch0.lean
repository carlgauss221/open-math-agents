import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck013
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

theorem nearEightLargeSecondFartherBlock21Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock21Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock21Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock21Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock21Head0SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondFartherBlock21Head0SplitS2SplitT1
    (nearEightLargeSecondFartherBlock21Head0SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock21Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock21Head0SplitS2Split)

theorem nearEightLargeSecondFartherBlock21Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock21Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock21Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock21Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 117845041088275939327, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock21Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock21Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock21Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock21Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondFartherBlock21Head0SplitS4
    (nearEightLargeSecondFartherBlock21Head0SplitTail)))))

theorem nearEightLargeSecondFartherBlock21Head0 :
    ((squareSecondFartherHeads21.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads21.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 1534538522631621049663)])
    nearEightLargeSecondFartherBlock21Head0Split

theorem nearEightLargeSecondFartherBlock21Tail :
    (squareSecondFartherHeads21.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock21 :
    squareSecondFartherHeads21.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock21Head0
    (nearEightLargeSecondFartherBlock21Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
