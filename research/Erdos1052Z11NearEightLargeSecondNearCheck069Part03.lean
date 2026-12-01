import Erdos1052Z11NearEightLargeSecondNearCheck069Part00
import Erdos1052Z11NearEightLargeSecondNearCheck069Part01
import Erdos1052Z11NearEightLargeSecondNearCheck069Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck068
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

theorem nearEightLargeSecondNearBlock121Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 921302829984080986111 ([222800780807521697791,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 921302829984080986111 ([222800780807521697791,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 921302829984080986111 ([222800780807521697791,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 921302829984080986111 ([222800780807521697791,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 527497616439822516223, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock121Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock121Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock121Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock121Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock121Head1SplitS4
    (nearEightLargeSecondNearBlock121Head1SplitTail)))))

theorem nearEightLargeSecondNearBlock121Head1 :
    ((squareSecondNearHeads121.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads121.drop 1).take 1 = [(222800780807521697791, 527497616439822516223, 921302829984080986111)])
    nearEightLargeSecondNearBlock121Head1Split

theorem nearEightLargeSecondNearBlock121Head2SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head2SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head2SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head2SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock121Head2SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock121Head2SplitS0SplitT1
    (nearEightLargeSecondNearBlock121Head2SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock121Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock121Head2SplitS0Split)

theorem nearEightLargeSecondNearBlock121Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head2SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 527497616439822516223, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock121Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock121Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock121Head2SplitS2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock121Head2SplitS3
    (nearEightLargeSecondNearBlock121Head2SplitTail))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
