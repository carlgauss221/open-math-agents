import Erdos1052Z11NearEightLargeSecondFartherCheck032Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck031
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

theorem nearEightLargeSecondFartherBlock50Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock50Head1SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondFartherBlock50Head1SplitS1SplitT1
    (nearEightLargeSecondFartherBlock50Head1SplitS1SplitTail))

theorem nearEightLargeSecondFartherBlock50Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock50Head1SplitS1Split)

theorem nearEightLargeSecondFartherBlock50Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 177917354031751407391, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock50Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock50Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock50Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondFartherBlock50Head1SplitS3
    (nearEightLargeSecondFartherBlock50Head1SplitTail))))

theorem nearEightLargeSecondFartherBlock50Head1 :
    ((squareSecondFartherHeads50.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads50.drop 1).take 1 = [(81018465710462545231, 177917354031751407391, 527497616439822516223)])
    nearEightLargeSecondFartherBlock50Head1Split

theorem nearEightLargeSecondFartherBlock50Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 574669824898593973831 ([81018465710462545231,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 574669824898593973831 ([81018465710462545231,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
