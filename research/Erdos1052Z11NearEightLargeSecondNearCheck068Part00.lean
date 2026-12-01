import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck067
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

theorem nearEightLargeSecondNearBlock118Tail :
    (squareSecondNearHeads118.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock118 :
    squareSecondNearHeads118.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock118Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock118Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock118Head2
    (nearEightLargeSecondNearBlock118Tail)))

theorem nearEightLargeSecondNearBlock119Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1371287748987116736511 ([222800780807521697791,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1371287748987116736511 ([222800780807521697791,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock119Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1371287748987116736511 ([222800780807521697791,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1371287748987116736511 ([222800780807521697791,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock119Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1371287748987116736511 ([222800780807521697791,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1371287748987116736511 ([222800780807521697791,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock119Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1371287748987116736511 ([222800780807521697791,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1371287748987116736511 ([222800780807521697791,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock119Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 487300670404803166207, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock119Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock119Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock119Head0SplitS2
    (nearEightLargeSecondNearBlock119Head0SplitTail)))

theorem nearEightLargeSecondNearBlock119Head0 :
    ((squareSecondNearHeads119.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads119.drop 0).take 1 = [(222800780807521697791, 487300670404803166207, 1371287748987116736511)])
    nearEightLargeSecondNearBlock119Head0Split

theorem nearEightLargeSecondNearBlock119Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1534538522631621049663 ([222800780807521697791,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1534538522631621049663 ([222800780807521697791,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock119Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1534538522631621049663 ([222800780807521697791,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1534538522631621049663 ([222800780807521697791,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock119Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1534538522631621049663 ([222800780807521697791,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 1534538522631621049663 ([222800780807521697791,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock119Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 487300670404803166207, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock119Head1SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock119Head1SplitS1
    (nearEightLargeSecondNearBlock119Head1SplitTail))

theorem nearEightLargeSecondNearBlock119Head1 :
    ((squareSecondNearHeads119.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads119.drop 1).take 1 = [(222800780807521697791, 487300670404803166207, 1534538522631621049663)])
    nearEightLargeSecondNearBlock119Head1Split

theorem nearEightLargeSecondNearBlock119Head2 :
    ((squareSecondNearHeads119.drop 2).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
