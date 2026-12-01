import Erdos1052Z11NearEightLargeSecondNearCheck038Part00
import Erdos1052Z11NearEightLargeSecondNearCheck038Part01
import Erdos1052Z11NearEightLargeSecondNearCheck038Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck037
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

theorem nearEightLargeSecondNearBlock69Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4380161736887551497871 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4380161736887551497871 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock69Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4380161736887551497871 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4380161736887551497871 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock69Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4380161736887551497871 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock69Head0SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondNearBlock69Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock69Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock69Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [4380161736887551497871])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock69Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock69Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4633559988187553595391 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4633559988187553595391 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock69Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4633559988187553595391 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4633559988187553595391 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock69Head0SplitS3SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4633559988187553595391 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4633559988187553595391 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock69Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4633559988187553595391 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4633559988187553595391 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock69Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4633559988187553595391 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock69Head0SplitS3SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondNearBlock69Head0SplitS3SplitT1
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondNearBlock69Head0SplitS3SplitT2
    (nearEightLargeSecondNearBlock69Head0SplitS3SplitTail)))

theorem nearEightLargeSecondNearBlock69Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [4633559988187553595391])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock69Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock69Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock69Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock69Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock69Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 527497616439822516223, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock69Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock69Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock69Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock69Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock69Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock69Head0SplitS5
    (nearEightLargeSecondNearBlock69Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock69Head0 :
    ((squareSecondNearHeads69.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads69.drop 0).take 1 = [(177917354031751407391, 527497616439822516223, 648147725985517666303)])
    nearEightLargeSecondNearBlock69Head0Split

theorem nearEightLargeSecondNearBlock69Tail :
    (squareSecondNearHeads69.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock69 :
    squareSecondNearHeads69.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock69Head0
    (nearEightLargeSecondNearBlock69Tail)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
