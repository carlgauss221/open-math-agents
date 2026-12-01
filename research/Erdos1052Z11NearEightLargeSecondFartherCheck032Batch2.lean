import Erdos1052Z11NearEightLargeSecondFartherCheck032Batch1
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

theorem nearEightLargeSecondFartherBlock50Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [527497616439822516223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock50Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock50Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock50Head0SplitS2SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondFartherBlock50Head0SplitS2SplitT1
    (nearEightLargeSecondFartherBlock50Head0SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock50Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock50Head0SplitS2Split)

theorem nearEightLargeSecondFartherBlock50Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 487300670404803166207 ([81018465710462545231,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock50Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 177917354031751407391, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock50Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock50Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock50Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock50Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondFartherBlock50Head0SplitS4
    (nearEightLargeSecondFartherBlock50Head0SplitTail)))))

theorem nearEightLargeSecondFartherBlock50Head0 :
    ((squareSecondFartherHeads50.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads50.drop 0).take 1 = [(81018465710462545231, 177917354031751407391, 487300670404803166207)])
    nearEightLargeSecondFartherBlock50Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
