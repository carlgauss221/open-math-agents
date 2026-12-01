import Erdos1052Z11NearEightLargeSecondNearCheck053Part00
import Erdos1052Z11NearEightLargeSecondNearCheck053Part01
import Erdos1052Z11NearEightLargeSecondNearCheck053Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck052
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

theorem nearEightLargeSecondNearBlock96Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock96Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock96Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock96Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondNearBlock96Head0SplitS0SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondNearBlock96Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock96Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock96Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1197513616878056488663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock96Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock96Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock96Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock96Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock96Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock96Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 ([222800780807521697791,342821937246779184127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock96Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 342821937246779184127, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock96Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock96Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock96Head0SplitS2
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock96Head0SplitS3
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeSecondNearBlock96Head0SplitS4
    (nearEightLargeSecondNearBlock96Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock96Head0 :
    ((squareSecondNearHeads96.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads96.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 891203123142730227457)])
    nearEightLargeSecondNearBlock96Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
