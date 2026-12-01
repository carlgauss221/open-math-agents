import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck037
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

theorem nearEightLargeSecondFartherBlock58Head0 :
    ((squareSecondFartherHeads58.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads58.drop 0).take 1 = [(104485412229994807747, 117845041088275939327, 383634630657928331263)])
    nearEightLargeSecondFartherBlock58Head0Split

theorem nearEightLargeSecondFartherBlock58Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 117845041088275939327, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock58Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock58Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeSecondFartherBlock58Head1SplitS2
    (nearEightLargeSecondFartherBlock58Head1SplitTail)))

theorem nearEightLargeSecondFartherBlock58Head1 :
    ((squareSecondFartherHeads58.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads58.drop 1).take 1 = [(104485412229994807747, 117845041088275939327, 487300670404803166207)])
    nearEightLargeSecondFartherBlock58Head1Split

theorem nearEightLargeSecondFartherBlock58Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 117845041088275939327, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock58Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeSecondFartherBlock58Head2SplitS1
    (nearEightLargeSecondFartherBlock58Head2SplitTail))

theorem nearEightLargeSecondFartherBlock58Head2 :
    ((squareSecondFartherHeads58.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads58.drop 2).take 1 = [(104485412229994807747, 117845041088275939327, 527497616439822516223)])
    nearEightLargeSecondFartherBlock58Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
