import Erdos1052Z11NearEightLargeSecondNearCheck021Part00
import Erdos1052Z11NearEightLargeSecondNearCheck021Part01
import Erdos1052Z11NearEightLargeSecondNearCheck021Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck020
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

theorem nearEightLargeSecondNearBlock38Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock38Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock38Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 342821937246779184127, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock38Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock38Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock38Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock38Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock38Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock38Head0SplitS5
    (nearEightLargeSecondNearBlock38Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock38Head0 :
    ((squareSecondNearHeads38.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads38.drop 0).take 1 = [(177917354031751407391, 342821937246779184127, 1197513616878056488663)])
    nearEightLargeSecondNearBlock38Head0Split

theorem nearEightLargeSecondNearBlock38Tail :
    (squareSecondNearHeads38.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock38 :
    squareSecondNearHeads38.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock38Head0
    (nearEightLargeSecondNearBlock38Tail)

theorem nearEightLargeSecondNearBlock39Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock39Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 2).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock39Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 8).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock39Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock39Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock39Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondNearBlock39Head0SplitS0SplitT1
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock39Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock39Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock39Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [4380161736887551497871])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock39Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock39Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock39Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1534538522631621049663 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
