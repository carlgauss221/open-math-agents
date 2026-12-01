import Erdos1052Z11NearEightLargeSecondNearCheck035Part00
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

theorem nearEightLargeSecondNearBlock62Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock62Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock62Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 ([177917354031751407391,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock62Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 487300670404803166207, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock62Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock62Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock62Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock62Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondNearBlock62Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondNearBlock62Head0SplitS5
    (nearEightLargeSecondNearBlock62Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock62Head0 :
    ((squareSecondNearHeads62.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads62.drop 0).take 1 = [(177917354031751407391, 487300670404803166207, 648147725985517666303)])
    nearEightLargeSecondNearBlock62Head0Split

theorem nearEightLargeSecondNearBlock62Tail :
    (squareSecondNearHeads62.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock62 :
    squareSecondNearHeads62.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock62Head0
    (nearEightLargeSecondNearBlock62Tail)

theorem nearEightLargeSecondNearBlock63Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock63Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock63Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock63Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock63Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock63Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock63Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock63Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock63Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock63Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock63Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock63Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 ([177917354031751407391,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock63Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
