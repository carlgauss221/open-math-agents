import Erdos1052Z11NearEightLargeSecondFartherCheck023Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck022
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

theorem nearEightLargeSecondFartherBlock34Head0 :
    ((squareSecondFartherHeads34.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads34.drop 0).take 1 = [(70243201813508792023, 383634630657928331263, 527497616439822516223)])
    nearEightLargeSecondFartherBlock34Head0Split

theorem nearEightLargeSecondFartherBlock34Head1 :
    ((squareSecondFartherHeads34.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock34Head2 :
    ((squareSecondFartherHeads34.drop 2).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock34Head3 :
    ((squareSecondFartherHeads34.drop 5).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock34Head4 :
    ((squareSecondFartherHeads34.drop 10).take 14).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock34Tail :
    (squareSecondFartherHeads34.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock34 :
    squareSecondFartherHeads34.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock34Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock34Head1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeSecondFartherBlock34Head2
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondFartherBlock34Head3
    (all_of_parent_slice (i := 10) (k := 14) nearEightLargeSecondFartherBlock34Head4
    (nearEightLargeSecondFartherBlock34Tail)))))

theorem nearEightLargeSecondFartherBlock35Head0 :
    ((squareSecondFartherHeads35.drop 0).take 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 487300670404803166207 ([81018465710462545231,104485412229994807747,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 487300670404803166207 ([81018465710462545231,104485412229994807747,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 487300670404803166207 ([81018465710462545231,104485412229994807747,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 487300670404803166207 ([81018465710462545231,104485412229994807747,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
