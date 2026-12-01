import Erdos1052Z11NearEightLargeSecondNearCheck088Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck087
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondNearHeads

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

theorem nearEightLargeSecondNearBlock149Head5 :
    ((squareSecondNearHeads149.drop 5).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock149Tail :
    (squareSecondNearHeads149.drop 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock149 :
    squareSecondNearHeads149.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock149Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock149Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock149Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock149Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock149Head4
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeSecondNearBlock149Head5
    (nearEightLargeSecondNearBlock149Tail))))))

theorem nearEightLargeSecondNearBlock150Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 5).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock150Head0SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 8) nearEightLargeSecondNearBlock150Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock150Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock150Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock150Head0SplitS1Split)

theorem nearEightLargeSecondNearBlock150Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
