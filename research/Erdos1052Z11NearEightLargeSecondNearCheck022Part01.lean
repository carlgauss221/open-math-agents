import Erdos1052Z11NearEightLargeSecondNearCheck022Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck021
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

theorem nearEightLargeSecondNearBlock39Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock39Head0SplitS3SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeSecondNearBlock39Head0SplitS3SplitT1
    (nearEightLargeSecondNearBlock39Head0SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock39Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock39Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock39Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock39Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock39Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock39Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 342821937246779184127, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock39Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock39Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock39Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock39Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock39Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock39Head0SplitS5
    (nearEightLargeSecondNearBlock39Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock39Head0 :
    ((squareSecondNearHeads39.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads39.drop 0).take 1 = [(177917354031751407391, 342821937246779184127, 1534538522631621049663)])
    nearEightLargeSecondNearBlock39Head0Split

theorem nearEightLargeSecondNearBlock39Tail :
    (squareSecondNearHeads39.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock39 :
    squareSecondNearHeads39.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock39Head0
    (nearEightLargeSecondNearBlock39Tail)

theorem nearEightLargeSecondNearBlock40Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 6).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondNearBlock40Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondNearBlock40Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock40Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock40Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [4380161736887551497871])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock40Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock40Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
