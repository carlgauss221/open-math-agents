import Erdos1052Z11NearEightLargeSecondNearCheck066Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck065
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

theorem nearEightLargeSecondNearBlock116Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 487300670404803166207, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock116Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock116Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock116Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock116Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock116Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock116Head0SplitS5
    (nearEightLargeSecondNearBlock116Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock116Head0 :
    ((squareSecondNearHeads116.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads116.drop 0).take 1 = [(222800780807521697791, 487300670404803166207, 527497616439822516223)])
    nearEightLargeSecondNearBlock116Head0Split

theorem nearEightLargeSecondNearBlock116Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondNearBlock116Head1SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondNearBlock116Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock116Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock116Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock116Head1SplitS0Split)

theorem nearEightLargeSecondNearBlock116Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
