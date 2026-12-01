import Erdos1052Z11NearEightLargeSecondNearCheck056Part00
import Erdos1052Z11NearEightLargeSecondNearCheck056Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck055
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

theorem nearEightLargeSecondNearBlock100Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock100Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock100Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 383634630657928331263, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock100Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock100Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock100Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock100Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock100Head0SplitS4
    (nearEightLargeSecondNearBlock100Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock100Head0 :
    ((squareSecondNearHeads100.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads100.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 487300670404803166207)])
    nearEightLargeSecondNearBlock100Head0Split

theorem nearEightLargeSecondNearBlock100Tail :
    (squareSecondNearHeads100.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock100 :
    squareSecondNearHeads100.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock100Head0
    (nearEightLargeSecondNearBlock100Tail)

theorem nearEightLargeSecondNearBlock101Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock101Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock101Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock101Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock101Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock101Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondNearBlock101Head0SplitS0SplitT1
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock101Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock101Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock101Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock101Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock101Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 3011361496229313396223 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 3011361496229313396223 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
