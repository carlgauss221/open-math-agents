import Erdos1052Z11NearEightLargeSecondNearCheck040Part00
import Erdos1052Z11NearEightLargeSecondNearCheck040Part01
import Erdos1052Z11NearEightLargeSecondNearCheck040Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck039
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

theorem nearEightLargeSecondNearBlock72Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1197513616878056488663 ([177917354031751407391,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1197513616878056488663 ([177917354031751407391,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock72Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1197513616878056488663 ([177917354031751407391,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1197513616878056488663 ([177917354031751407391,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock72Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1197513616878056488663 ([177917354031751407391,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1197513616878056488663 ([177917354031751407391,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock72Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 527497616439822516223, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock72Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock72Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock72Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock72Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock72Head1SplitS4
    (nearEightLargeSecondNearBlock72Head1SplitTail)))))

theorem nearEightLargeSecondNearBlock72Head1 :
    ((squareSecondNearHeads72.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads72.drop 1).take 1 = [(177917354031751407391, 527497616439822516223, 1197513616878056488663)])
    nearEightLargeSecondNearBlock72Head1Split

theorem nearEightLargeSecondNearBlock72Tail :
    (squareSecondNearHeads72.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock72 :
    squareSecondNearHeads72.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock72Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock72Head1
    (nearEightLargeSecondNearBlock72Tail))

theorem nearEightLargeSecondNearBlock73Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock73Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock73Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock73Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock73Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock73Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock73Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondNearBlock73Head0SplitS1SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondNearBlock73Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock73Head0SplitS1SplitTail))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
