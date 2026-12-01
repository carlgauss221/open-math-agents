import Erdos1052Z11NearEightLargeSecondNearCheck074Part00
import Erdos1052Z11NearEightLargeSecondNearCheck074Part01
import Erdos1052Z11NearEightLargeSecondNearCheck074Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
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

theorem nearEightLargeSecondNearBlock129Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock129Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock129Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock129Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock129Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondNearBlock129Head0SplitS3SplitT0
    (nearEightLargeSecondNearBlock129Head0SplitS3SplitTail)

theorem nearEightLargeSecondNearBlock129Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock129Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock129Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock129Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 342821937246779184127, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock129Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock129Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock129Head0SplitS2
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock129Head0SplitS3
    (nearEightLargeSecondNearBlock129Head0SplitTail))))

theorem nearEightLargeSecondNearBlock129Head0 :
    ((squareSecondNearHeads129.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads129.drop 0).take 1 = [(314422407899058274303, 342821937246779184127, 574669824898593973831)])
    nearEightLargeSecondNearBlock129Head0Split

theorem nearEightLargeSecondNearBlock129Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
