import Erdos1052Z11NearEightLargeSecondNearCheck018Part00
import Erdos1052Z11NearEightLargeSecondNearCheck018Part01
import Erdos1052Z11NearEightLargeSecondNearCheck018Part02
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

theorem nearEightLargeSecondNearBlock34Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 3).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS0SplitT4 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 5).take 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 16).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 39212932150208625594367 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS0SplitT1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS0SplitT2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock34Head0SplitS0SplitT3
    (all_of_parent_slice (i := 5) (k := 11) nearEightLargeSecondNearBlock34Head0SplitS0SplitT4
    (nearEightLargeSecondNearBlock34Head0SplitS0SplitTail)))))

theorem nearEightLargeSecondNearBlock34Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [39212932150208625594367])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock34Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock34Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 43881208024350580539391 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 43881208024350580539391)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 43881208024350580539391 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 43881208024350580539391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 43881208024350580539391 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 43881208024350580539391)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 43881208024350580539391 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 43881208024350580539391)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
