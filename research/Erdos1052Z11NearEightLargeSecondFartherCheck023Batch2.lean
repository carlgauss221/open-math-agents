import Erdos1052Z11NearEightLargeSecondFartherCheck023Batch1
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

theorem nearEightLargeSecondFartherBlock35Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 487300670404803166207 ([81018465710462545231,104485412229994807747,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 487300670404803166207 ([81018465710462545231,104485412229994807747,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 487300670404803166207 ([81018465710462545231,104485412229994807747,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 487300670404803166207 ([81018465710462545231,104485412229994807747,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 104485412229994807747, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock35Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock35Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock35Head1SplitS2
    (nearEightLargeSecondFartherBlock35Head1SplitTail)))

theorem nearEightLargeSecondFartherBlock35Head1 :
    ((squareSecondFartherHeads35.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads35.drop 9).take 1 = [(81018465710462545231, 104485412229994807747, 487300670404803166207)])
    nearEightLargeSecondFartherBlock35Head1Split

theorem nearEightLargeSecondFartherBlock35Head2SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 3011361496229313396223 (extendProducts ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 3011361496229313396223 (extendProducts ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head2SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 3011361496229313396223 (extendProducts ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 6).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 3011361496229313396223 (extendProducts ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head2SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 3011361496229313396223 (extendProducts ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 3011361496229313396223 (extendProducts ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head2SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 3011361496229313396223 (extendProducts ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock35Head2SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock35Head2SplitS0SplitT1
    (nearEightLargeSecondFartherBlock35Head2SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock35Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock35Head2SplitS0Split)

theorem nearEightLargeSecondFartherBlock35Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
