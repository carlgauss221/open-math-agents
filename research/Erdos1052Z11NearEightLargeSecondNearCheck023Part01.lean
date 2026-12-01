import Erdos1052Z11NearEightLargeSecondNearCheck023Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck022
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

theorem nearEightLargeSecondNearBlock41Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1684930904856882839551 ([177917354031751407391,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1684930904856882839551 ([177917354031751407391,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock41Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1684930904856882839551 ([177917354031751407391,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1684930904856882839551 ([177917354031751407391,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock41Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 342821937246779184127, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock41Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock41Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock41Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock41Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock41Head0SplitS4
    (nearEightLargeSecondNearBlock41Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock41Head0 :
    ((squareSecondNearHeads41.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads41.drop 0).take 1 = [(177917354031751407391, 342821937246779184127, 1684930904856882839551)])
    nearEightLargeSecondNearBlock41Head0Split

theorem nearEightLargeSecondNearBlock41Tail :
    (squareSecondNearHeads41.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock41 :
    squareSecondNearHeads41.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock41Head0
    (nearEightLargeSecondNearBlock41Tail)

theorem nearEightLargeSecondNearBlock42Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock42Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock42Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4380161736887551497871) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeSecondNearBlock42Head0SplitS0SplitT0
    (nearEightLargeSecondNearBlock42Head0SplitS0SplitTail)

theorem nearEightLargeSecondNearBlock42Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [4380161736887551497871])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock42Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock42Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock42Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 2).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock42Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock42Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 4633559988187553595391 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock42Head0SplitS1SplitT0
    (all_of_parent_slice (i := 2) (k := 8) nearEightLargeSecondNearBlock42Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock42Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock42Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [4633559988187553595391])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock42Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
