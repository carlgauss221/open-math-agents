import Erdos1052Z11NearEightLargeSecondNearCheck035Part00
import Erdos1052Z11NearEightLargeSecondNearCheck035Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck034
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

theorem nearEightLargeSecondNearBlock63Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock63Head0SplitS2SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock63Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock63Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock63Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock63Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock63Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 487300670404803166207, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock63Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock63Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock63Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock63Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock63Head0SplitS4
    (nearEightLargeSecondNearBlock63Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock63Head0 :
    ((squareSecondNearHeads63.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads63.drop 0).take 1 = [(177917354031751407391, 487300670404803166207, 891203123142730227457)])
    nearEightLargeSecondNearBlock63Head0Split

theorem nearEightLargeSecondNearBlock63Tail :
    (squareSecondNearHeads63.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63 :
    squareSecondNearHeads63.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock63Head0
    (nearEightLargeSecondNearBlock63Tail)

theorem nearEightLargeSecondNearBlock64Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock64Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock64Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock64Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock64Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock64Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondNearBlock64Head0SplitS0SplitT1
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock64Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock64Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock64Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock64Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
