import Erdos1052Z11NearEightLargeSecondNearCheck018Part00
import Erdos1052Z11NearEightLargeSecondNearCheck018Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck017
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

theorem nearEightLargeSecondNearBlock32Head4 :
    ((squareSecondNearHeads32.drop 8).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head5 :
    ((squareSecondNearHeads32.drop 10).take 14).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Tail :
    (squareSecondNearHeads32.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32 :
    squareSecondNearHeads32.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock32Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock32Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock32Head2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock32Head3
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeSecondNearBlock32Head4
    (all_of_parent_slice (i := 10) (k := 14) nearEightLargeSecondNearBlock32Head5
    (nearEightLargeSecondNearBlock32Tail))))))

theorem nearEightLargeSecondNearBlock33 :
    squareSecondNearHeads33.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 2).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
