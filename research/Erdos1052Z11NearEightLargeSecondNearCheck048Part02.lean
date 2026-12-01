import Erdos1052Z11NearEightLargeSecondNearCheck048Part00
import Erdos1052Z11NearEightLargeSecondNearCheck048Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck047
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

theorem nearEightLargeSecondNearBlock85Head1 :
    ((squareSecondNearHeads85.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock85Head2 :
    ((squareSecondNearHeads85.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock85Head3 :
    ((squareSecondNearHeads85.drop 10).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock85Head4 :
    ((squareSecondNearHeads85.drop 17).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock85Tail :
    (squareSecondNearHeads85.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock85 :
    squareSecondNearHeads85.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock85Head0
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock85Head1
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock85Head2
    (all_of_parent_slice (i := 10) (k := 7) nearEightLargeSecondNearBlock85Head3
    (all_of_parent_slice (i := 17) (k := 7) nearEightLargeSecondNearBlock85Head4
    (nearEightLargeSecondNearBlock85Tail)))))

theorem nearEightLargeSecondNearBlock86 :
    squareSecondNearHeads86.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock87Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 60336654983836014215167 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 60336654983836014215167)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 60336654983836014215167 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 60336654983836014215167)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
