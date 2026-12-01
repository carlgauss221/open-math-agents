import Erdos1052Z11NearEightLargeSecondNearCheck055Part00
import Erdos1052Z11NearEightLargeSecondNearCheck055Part01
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

theorem nearEightLargeSecondNearBlock99Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 342821937246779184127, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock99Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock99Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock99Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock99Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock99Head0SplitS4
    (nearEightLargeSecondNearBlock99Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock99Head0 :
    ((squareSecondNearHeads99.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads99.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 1197513616878056488663)])
    nearEightLargeSecondNearBlock99Head0Split

theorem nearEightLargeSecondNearBlock99Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 1545350439897193424527 (extendProducts ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 1545350439897193424527 (extendProducts ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 1545350439897193424527 (extendProducts ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 1545350439897193424527 (extendProducts ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 1545350439897193424527 (extendProducts ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 1545350439897193424527 (extendProducts ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 1545350439897193424527 (extendProducts ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock99Head1SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeSecondNearBlock99Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock99Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock99Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 ([222800780807521697791,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock99Head1SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
