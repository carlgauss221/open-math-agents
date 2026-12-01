import Erdos1052Z11NearEightLargeSecondNearCheck021Part00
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

theorem nearEightLargeSecondNearBlock37Head4 :
    ((squareSecondNearHeads37.drop 4).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock37Tail :
    (squareSecondNearHeads37.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock37 :
    squareSecondNearHeads37.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock37Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock37Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock37Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock37Head3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock37Head4
    (nearEightLargeSecondNearBlock37Tail)))))

theorem nearEightLargeSecondNearBlock38Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock38Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock38Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock38Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 7).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock38Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 16).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock38Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock38Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock38Head0SplitS0SplitT1
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock38Head0SplitS0SplitT2
    (all_of_parent_slice (i := 7) (k := 9) nearEightLargeSecondNearBlock38Head0SplitS0SplitT3
    (nearEightLargeSecondNearBlock38Head0SplitS0SplitTail))))

theorem nearEightLargeSecondNearBlock38Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock38Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
