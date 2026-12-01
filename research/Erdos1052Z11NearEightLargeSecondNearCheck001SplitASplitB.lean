import Erdos1052Z11NearEightLargeSecondNearCheck001SplitASplitA
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck000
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

theorem nearEightLargeSecondNearBlock1Head1 :
    ((squareSecondNearHeads1.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads1.drop 1).take 1 = [(117845041088275939327, 1197513616878056488663, 10953302443211727306751)])
    nearEightLargeSecondNearBlock1Head1Split

theorem nearEightLargeSecondNearBlock1Tail :
    (squareSecondNearHeads1.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock1 :
    squareSecondNearHeads1.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock1Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock1Head1
    (nearEightLargeSecondNearBlock1Tail))

theorem nearEightLargeSecondNearBlock2Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock2Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock2Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock2Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock2Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock2Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeSecondNearBlock2Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock2Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock2Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock2Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [96363567882850084585471])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock2Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock2Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 101141889185838745468927 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 101141889185838745468927)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 101141889185838745468927 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 101141889185838745468927)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock2Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 101141889185838745468927 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 101141889185838745468927)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 101141889185838745468927 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 101141889185838745468927)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock2Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 101141889185838745468927 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 101141889185838745468927)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 101141889185838745468927 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 101141889185838745468927)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock2Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 101141889185838745468927 (extendProducts ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear) 101141889185838745468927) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock2Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock2Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock2Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock2Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 ([117845041088275939327,1197513616878056488663,10970302006087645134847].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [101141889185838745468927])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock2Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
