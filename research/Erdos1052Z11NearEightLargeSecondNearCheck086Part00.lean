import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck085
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

theorem nearEightLargeSecondNearBlock145Head10 :
    ((squareSecondNearHeads145.drop 20).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145Head11 :
    ((squareSecondNearHeads145.drop 21).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145Tail :
    (squareSecondNearHeads145.drop 22).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145 :
    squareSecondNearHeads145.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock145Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock145Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock145Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock145Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock145Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondNearBlock145Head5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondNearBlock145Head6
    (all_of_parent_slice (i := 12) (k := 6) nearEightLargeSecondNearBlock145Head7
    (all_of_parent_slice (i := 18) (k := 1) nearEightLargeSecondNearBlock145Head8
    (all_of_parent_slice (i := 19) (k := 1) nearEightLargeSecondNearBlock145Head9
    (all_of_parent_slice (i := 20) (k := 1) nearEightLargeSecondNearBlock145Head10
    (all_of_parent_slice (i := 21) (k := 1) nearEightLargeSecondNearBlock145Head11
    (nearEightLargeSecondNearBlock145Tail))))))))))))

theorem nearEightLargeSecondNearBlock146Head0 :
    ((squareSecondNearHeads146.drop 0).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock146Head1 :
    ((squareSecondNearHeads146.drop 7).take 17).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock146Tail :
    (squareSecondNearHeads146.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock146 :
    squareSecondNearHeads146.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondNearBlock146Head0
    (all_of_parent_slice (i := 7) (k := 17) nearEightLargeSecondNearBlock146Head1
    (nearEightLargeSecondNearBlock146Tail))

theorem nearEightLargeSecondNearBlock147Head0 :
    ((squareSecondNearHeads147.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock147Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
