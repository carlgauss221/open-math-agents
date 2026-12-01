import Erdos1052Z11NearEightLargeSecondNearCheck037Part00
import Erdos1052Z11NearEightLargeSecondNearCheck037Part01
import Erdos1052Z11NearEightLargeSecondNearCheck037Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck036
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

theorem nearEightLargeSecondNearBlock67Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1684930904856882839551 ([177917354031751407391,487300670404803166207,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1684930904856882839551 ([177917354031751407391,487300670404803166207,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock67Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1684930904856882839551 ([177917354031751407391,487300670404803166207,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1684930904856882839551 ([177917354031751407391,487300670404803166207,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock67Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 487300670404803166207, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock67Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock67Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock67Head1SplitS2
    (nearEightLargeSecondNearBlock67Head1SplitTail)))

theorem nearEightLargeSecondNearBlock67Head1 :
    ((squareSecondNearHeads67.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads67.drop 1).take 1 = [(177917354031751407391, 487300670404803166207, 1684930904856882839551)])
    nearEightLargeSecondNearBlock67Head1Split

theorem nearEightLargeSecondNearBlock67Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock67Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock67Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock67Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 487300670404803166207, 1729323243444820508671) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock67Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 5) nearEightLargeSecondNearBlock67Head2SplitS1
    (nearEightLargeSecondNearBlock67Head2SplitTail))

theorem nearEightLargeSecondNearBlock67Head2 :
    ((squareSecondNearHeads67.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads67.drop 2).take 1 = [(177917354031751407391, 487300670404803166207, 1729323243444820508671)])
    nearEightLargeSecondNearBlock67Head2Split

theorem nearEightLargeSecondNearBlock67Head3 :
    ((squareSecondNearHeads67.drop 3).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock67Tail :
    (squareSecondNearHeads67.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock67 :
    squareSecondNearHeads67.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock67Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock67Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock67Head2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock67Head3
    (nearEightLargeSecondNearBlock67Tail))))

theorem nearEightLargeSecondNearBlock68Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
