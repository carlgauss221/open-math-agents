import Erdos1052Z11NearEightLargeSecondNearCheck000SplitA
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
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

theorem nearEightLargeSecondNearBlock0Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 442706750321874050220031 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 442706750321874050220031)).drop 2).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 442706750321874050220031 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 442706750321874050220031)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock0Head0SplitS4SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 442706750321874050220031 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 442706750321874050220031)).drop 7).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 442706750321874050220031 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 442706750321874050220031)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock0Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 442706750321874050220031 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 442706750321874050220031)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 442706750321874050220031 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 442706750321874050220031)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock0Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 442706750321874050220031 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 442706750321874050220031) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock0Head0SplitS4SplitT0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock0Head0SplitS4SplitT1
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeSecondNearBlock0Head0SplitS4SplitT2
    (nearEightLargeSecondNearBlock0Head0SplitS4SplitTail)))

theorem nearEightLargeSecondNearBlock0Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [442706750321874050220031])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock0Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock0Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 540157559966330609481727 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 540157559966330609481727)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 540157559966330609481727 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 540157559966330609481727)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock0Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 540157559966330609481727 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 540157559966330609481727)).drop 3).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 540157559966330609481727 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 540157559966330609481727)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock0Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 540157559966330609481727 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 540157559966330609481727)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 540157559966330609481727 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 540157559966330609481727)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock0Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 540157559966330609481727 (extendProducts ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 540157559966330609481727) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock0Head0SplitS5SplitT0
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeSecondNearBlock0Head0SplitS5SplitT1
    (nearEightLargeSecondNearBlock0Head0SplitS5SplitTail))

theorem nearEightLargeSecondNearBlock0Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1 = [540157559966330609481727])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock0Head0SplitS5Split)

theorem nearEightLargeSecondNearBlock0Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock0Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock0Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock0Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1197513616878056488663, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock0Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock0Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock0Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock0Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock0Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock0Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock0Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 8) nearEightLargeSecondNearBlock0Head0SplitS7
    (nearEightLargeSecondNearBlock0Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock0Head0 :
    ((squareSecondNearHeads0.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads0.drop 0).take 1 = [(117845041088275939327, 1197513616878056488663, 9803234355530954362111)])
    nearEightLargeSecondNearBlock0Head0Split

theorem nearEightLargeSecondNearBlock0Tail :
    (squareSecondNearHeads0.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock0 :
    squareSecondNearHeads0.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock0Head0
    (nearEightLargeSecondNearBlock0Tail)

theorem nearEightLargeSecondNearBlock1Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock1Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock1Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock1Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock1Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeSecondNearBlock1Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock1Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock1Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [96363567882850084585471])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock1Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock1Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock1Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock1Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock1Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1197513616878056488663, 10884592478940280645777) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock1Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock1Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock1Head0SplitS2
    (nearEightLargeSecondNearBlock1Head0SplitTail)))

theorem nearEightLargeSecondNearBlock1Head0 :
    ((squareSecondNearHeads1.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads1.drop 0).take 1 = [(117845041088275939327, 1197513616878056488663, 10884592478940280645777)])
    nearEightLargeSecondNearBlock1Head0Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
