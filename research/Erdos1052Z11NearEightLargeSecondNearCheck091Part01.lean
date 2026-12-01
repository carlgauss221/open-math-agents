import Erdos1052Z11NearEightLargeSecondNearCheck091Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck090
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

theorem nearEightLargeSecondNearBlock154Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 648147725985517666303 ([421232720687428272127,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 648147725985517666303 ([421232720687428272127,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head2SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 648147725985517666303 ([421232720687428272127,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 648147725985517666303 ([421232720687428272127,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 648147725985517666303 ([421232720687428272127,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 648147725985517666303 ([421232720687428272127,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (421232720687428272127, 527497616439822516223, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock154Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock154Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock154Head2SplitS2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock154Head2SplitS3
    (nearEightLargeSecondNearBlock154Head2SplitTail))))

theorem nearEightLargeSecondNearBlock154Head2 :
    ((squareSecondNearHeads154.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads154.drop 4).take 1 = [(421232720687428272127, 527497616439822516223, 648147725985517666303)])
    nearEightLargeSecondNearBlock154Head2Split

theorem nearEightLargeSecondNearBlock154Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 891203123142730227457 ([421232720687428272127,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 891203123142730227457 ([421232720687428272127,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 891203123142730227457 ([421232720687428272127,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 891203123142730227457 ([421232720687428272127,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 891203123142730227457 ([421232720687428272127,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 891203123142730227457 ([421232720687428272127,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (421232720687428272127, 527497616439822516223, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock154Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondNearBlock154Head3SplitS1
    (nearEightLargeSecondNearBlock154Head3SplitTail))

theorem nearEightLargeSecondNearBlock154Head3 :
    ((squareSecondNearHeads154.drop 5).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads154.drop 5).take 1 = [(421232720687428272127, 527497616439822516223, 891203123142730227457)])
    nearEightLargeSecondNearBlock154Head3Split

theorem nearEightLargeSecondNearBlock154Head4 :
    ((squareSecondNearHeads154.drop 6).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head5 :
    ((squareSecondNearHeads154.drop 11).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
