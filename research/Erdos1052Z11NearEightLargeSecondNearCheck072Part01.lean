import Erdos1052Z11NearEightLargeSecondNearCheck072Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck071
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

theorem nearEightLargeSecondNearBlock124Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 1197513616878056488663 ([222800780807521697791,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 1197513616878056488663 ([222800780807521697791,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock124Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 1197513616878056488663 ([222800780807521697791,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 1197513616878056488663 ([222800780807521697791,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock124Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 648147725985517666303, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock124Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondNearBlock124Head3SplitS1
    (nearEightLargeSecondNearBlock124Head3SplitTail))

theorem nearEightLargeSecondNearBlock124Head3 :
    ((squareSecondNearHeads124.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads124.drop 3).take 1 = [(222800780807521697791, 648147725985517666303, 1197513616878056488663)])
    nearEightLargeSecondNearBlock124Head3Split

theorem nearEightLargeSecondNearBlock124Head4SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 1371287748987116736511 ([222800780807521697791,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 1371287748987116736511 ([222800780807521697791,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock124Head4SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 1371287748987116736511 ([222800780807521697791,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 1371287748987116736511 ([222800780807521697791,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock124Head4SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 1371287748987116736511 ([222800780807521697791,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 1371287748987116736511 ([222800780807521697791,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock124Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 648147725985517666303, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock124Head4SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock124Head4SplitS1
    (nearEightLargeSecondNearBlock124Head4SplitTail))

theorem nearEightLargeSecondNearBlock124Head4 :
    ((squareSecondNearHeads124.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads124.drop 4).take 1 = [(222800780807521697791, 648147725985517666303, 1371287748987116736511)])
    nearEightLargeSecondNearBlock124Head4Split

theorem nearEightLargeSecondNearBlock124Head5 :
    ((squareSecondNearHeads124.drop 5).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock124Head6 :
    ((squareSecondNearHeads124.drop 7).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock124Tail :
    (squareSecondNearHeads124.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock124 :
    squareSecondNearHeads124.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock124Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock124Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock124Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock124Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock124Head4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondNearBlock124Head5
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeSecondNearBlock124Head6
    (nearEightLargeSecondNearBlock124Tail)))))))

theorem nearEightLargeSecondNearBlock125Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 891203123142730227457 921302829984080986111 ([222800780807521697791,891203123142730227457,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 891203123142730227457 921302829984080986111 ([222800780807521697791,891203123142730227457,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
