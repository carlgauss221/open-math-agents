import Erdos1052Z11NearEightLargeSecondNearCheck085Part00
import Erdos1052Z11NearEightLargeSecondNearCheck085Part01
import Erdos1052Z11NearEightLargeSecondNearCheck085Part02
import Erdos1052Z11NearEightLargeSecondNearCheck085Part03
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck084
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

theorem nearEightLargeSecondNearBlock145Head9SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 648147725985517666303 891203123142730227457 ([342821937246779184127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 648147725985517666303 891203123142730227457 ([342821937246779184127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145Head9SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 648147725985517666303 891203123142730227457 ([342821937246779184127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 648147725985517666303 891203123142730227457 ([342821937246779184127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145Head9SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 648147725985517666303 891203123142730227457 ([342821937246779184127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 648147725985517666303 891203123142730227457 ([342821937246779184127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145Head9Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 648147725985517666303, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock145Head9SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock145Head9SplitS1
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock145Head9SplitS2
    (nearEightLargeSecondNearBlock145Head9SplitTail)))

theorem nearEightLargeSecondNearBlock145Head9 :
    ((squareSecondNearHeads145.drop 19).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads145.drop 19).take 1 = [(342821937246779184127, 648147725985517666303, 891203123142730227457)])
    nearEightLargeSecondNearBlock145Head9Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
