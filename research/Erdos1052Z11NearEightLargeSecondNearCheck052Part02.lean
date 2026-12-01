import Erdos1052Z11NearEightLargeSecondNearCheck052Part00
import Erdos1052Z11NearEightLargeSecondNearCheck052Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck051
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

theorem nearEightLargeSecondNearBlock93Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock93Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock93Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock93Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock93Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 314422407899058274303, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock93Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock93Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock93Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeSecondNearBlock93Head1SplitS3
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondNearBlock93Head1SplitS4
    (nearEightLargeSecondNearBlock93Head1SplitTail)))))

theorem nearEightLargeSecondNearBlock93Head1 :
    ((squareSecondNearHeads93.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads93.drop 1).take 1 = [(222800780807521697791, 314422407899058274303, 1371287748987116736511)])
    nearEightLargeSecondNearBlock93Head1Split

theorem nearEightLargeSecondNearBlock93Head2SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock93Head2SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock93Head2SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock93Head2SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock93Head2SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondNearBlock93Head2SplitS0SplitT1
    (nearEightLargeSecondNearBlock93Head2SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock93Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock93Head2SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
