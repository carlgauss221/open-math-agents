import Erdos1052Z11NearEightLargeSecondNearCheck055Part00
import Erdos1052Z11NearEightLargeSecondNearCheck055Part01
import Erdos1052Z11NearEightLargeSecondNearCheck055Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck054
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

theorem nearEightLargeSecondNearBlock99Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 342821937246779184127, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock99Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock99Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock99Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock99Head1SplitS3
    (nearEightLargeSecondNearBlock99Head1SplitTail))))

theorem nearEightLargeSecondNearBlock99Head1 :
    ((squareSecondNearHeads99.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads99.drop 1).take 1 = [(222800780807521697791, 342821937246779184127, 1534538522631621049663)])
    nearEightLargeSecondNearBlock99Head1Split

theorem nearEightLargeSecondNearBlock99Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 342821937246779184127, 1545350439897193424527) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock99Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeSecondNearBlock99Head2SplitS1
    (nearEightLargeSecondNearBlock99Head2SplitTail))

theorem nearEightLargeSecondNearBlock99Head2 :
    ((squareSecondNearHeads99.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads99.drop 2).take 1 = [(222800780807521697791, 342821937246779184127, 1545350439897193424527)])
    nearEightLargeSecondNearBlock99Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
