import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck086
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

theorem nearEightLargeSecondNearBlock148Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock148Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock148Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock148Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock148Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (383634630657928331263, 421232720687428272127, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock148Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock148Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock148Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock148Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock148Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock148Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondNearBlock148Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeSecondNearBlock148Head0SplitS7
    (nearEightLargeSecondNearBlock148Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock148Head0 :
    ((squareSecondNearHeads148.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads148.drop 0).take 1 = [(383634630657928331263, 421232720687428272127, 527497616439822516223)])
    nearEightLargeSecondNearBlock148Head0Split

theorem nearEightLargeSecondNearBlock148Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock148Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock148Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock148Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondNearBlock148Head1SplitS0SplitT0
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondNearBlock148Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock148Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock148Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock148Head1SplitS0Split)

theorem nearEightLargeSecondNearBlock148Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
