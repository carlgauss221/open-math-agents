import Erdos1052Z11NearEightLargeSecondNearCheck089Part00
import Erdos1052Z11NearEightLargeSecondNearCheck089Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck088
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

theorem nearEightLargeSecondNearBlock151Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (383634630657928331263, 527497616439822516223, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock151Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock151Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock151Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock151Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock151Head1SplitS4
    (nearEightLargeSecondNearBlock151Head1SplitTail)))))

theorem nearEightLargeSecondNearBlock151Head1 :
    ((squareSecondNearHeads151.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads151.drop 1).take 1 = [(383634630657928331263, 527497616439822516223, 648147725985517666303)])
    nearEightLargeSecondNearBlock151Head1Split

theorem nearEightLargeSecondNearBlock151Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 891203123142730227457 ([383634630657928331263,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 891203123142730227457 ([383634630657928331263,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 891203123142730227457 ([383634630657928331263,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 891203123142730227457 ([383634630657928331263,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 891203123142730227457 ([383634630657928331263,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 891203123142730227457 ([383634630657928331263,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 891203123142730227457 ([383634630657928331263,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 891203123142730227457 ([383634630657928331263,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (383634630657928331263, 527497616439822516223, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock151Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock151Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock151Head2SplitS2
    (nearEightLargeSecondNearBlock151Head2SplitTail)))

theorem nearEightLargeSecondNearBlock151Head2 :
    ((squareSecondNearHeads151.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads151.drop 2).take 1 = [(383634630657928331263, 527497616439822516223, 891203123142730227457)])
    nearEightLargeSecondNearBlock151Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
