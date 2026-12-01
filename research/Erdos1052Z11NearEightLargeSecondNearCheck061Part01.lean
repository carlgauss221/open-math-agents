import Erdos1052Z11NearEightLargeSecondNearCheck061Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck060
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

theorem nearEightLargeSecondNearBlock108Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock108Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock108Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock108Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock108Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock108Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock108Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock108Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock108Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock108Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock108Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock108Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock108Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock108Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 383634630657928331263, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock108Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock108Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock108Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock108Head0SplitS3
    (nearEightLargeSecondNearBlock108Head0SplitTail))))

theorem nearEightLargeSecondNearBlock108Head0 :
    ((squareSecondNearHeads108.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads108.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 1371287748987116736511)])
    nearEightLargeSecondNearBlock108Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
