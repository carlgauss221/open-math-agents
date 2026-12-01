import Erdos1052Z11NearEightLargeSecondFartherCheck027Batch0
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

theorem nearEightLargeSecondFartherBlock41Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock41Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock41Head0SplitS5SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondFartherBlock41Head0SplitS5SplitT1
    (nearEightLargeSecondFartherBlock41Head0SplitS5SplitTail))

theorem nearEightLargeSecondFartherBlock41Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock41Head0SplitS5Split)

theorem nearEightLargeSecondFartherBlock41Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock41Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock41Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock41Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 527497616439822516223 ([81018465710462545231,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock41Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 117845041088275939327, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock41Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock41Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock41Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock41Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock41Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock41Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock41Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock41Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeSecondFartherBlock41Head0SplitS8
    (nearEightLargeSecondFartherBlock41Head0SplitTail)))))))))

theorem nearEightLargeSecondFartherBlock41Head0 :
    ((squareSecondFartherHeads41.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads41.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 527497616439822516223)])
    nearEightLargeSecondFartherBlock41Head0Split

theorem nearEightLargeSecondFartherBlock41Tail :
    (squareSecondFartherHeads41.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock41 :
    squareSecondFartherHeads41.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock41Head0
    (nearEightLargeSecondFartherBlock41Tail)

theorem nearEightLargeSecondFartherBlock42Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 648147725985517666303 (extendProducts ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 648147725985517666303 (extendProducts ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
