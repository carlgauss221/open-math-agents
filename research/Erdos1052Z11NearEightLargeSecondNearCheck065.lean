import Erdos1052Z11NearEightLargeSecondNearCheck065Part00
import Erdos1052Z11NearEightLargeSecondNearCheck065Part01
import Erdos1052Z11NearEightLargeSecondNearCheck065Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck064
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

theorem nearEightLargeSecondNearBlock115Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 1534538522631621049663 ([222800780807521697791,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 1534538522631621049663 ([222800780807521697791,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock115Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 1534538522631621049663 ([222800780807521697791,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 1534538522631621049663 ([222800780807521697791,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock115Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 1534538522631621049663 ([222800780807521697791,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 1534538522631621049663 ([222800780807521697791,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock115Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 421232720687428272127, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock115Head2SplitS0
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeSecondNearBlock115Head2SplitS1
    (nearEightLargeSecondNearBlock115Head2SplitTail))

theorem nearEightLargeSecondNearBlock115Head2 :
    ((squareSecondNearHeads115.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads115.drop 2).take 1 = [(222800780807521697791, 421232720687428272127, 1534538522631621049663)])
    nearEightLargeSecondNearBlock115Head2Split

theorem nearEightLargeSecondNearBlock115Head3 :
    ((squareSecondNearHeads115.drop 3).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock115Head4 :
    ((squareSecondNearHeads115.drop 7).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock115Tail :
    (squareSecondNearHeads115.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock115 :
    squareSecondNearHeads115.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock115Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock115Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock115Head2
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock115Head3
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondNearBlock115Head4
    (nearEightLargeSecondNearBlock115Tail)))))

theorem nearEightLargeSecondNearBlock116Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock116Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock116Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock116Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock116Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock116Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock116Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 1545350439897193424527 (extendProducts ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 1545350439897193424527 (extendProducts ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
