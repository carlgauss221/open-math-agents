import Erdos1052Z11NearEightLargeFirstNearCheck046Part00
import Erdos1052Z11NearEightLargeFirstNearCheck046Part01
import Erdos1052Z11NearEightLargeFirstNearCheck046Part02
import Erdos1052Z11NearEightLargeFirstNearCheck045
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem nearEightLargeFirstNearBlock76Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355525965987071 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355525965987071 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock76Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355525965987071 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355525965987071 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock76Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355525965987071 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock76Head0SplitS4SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock76Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock76Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock76Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [9803234355525965987071])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock76Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock76Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock76Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock76Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock76Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock76Head0SplitS5SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock76Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock76Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock76Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock76Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock76Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock76Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock76Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 342821937246779184127, 1545350439897193424527) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock76Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock76Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock76Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock76Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock76Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock76Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock76Head0SplitS6
    (nearEightLargeFirstNearBlock76Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock76Head0 :
    ((squareFirstNearHeads76.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads76.drop 0).take 1 = [(177917354031751407391, 342821937246779184127, 1545350439897193424527)])
    nearEightLargeFirstNearBlock76Head0Split

theorem nearEightLargeFirstNearBlock76Tail :
    (squareFirstNearHeads76.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock76 :
    squareFirstNearHeads76.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock76Head0
    (nearEightLargeFirstNearBlock76Tail)

theorem nearEightLargeFirstNearBlock77Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1684930904856882839551 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1684930904856882839551 4380161736887551497871 (extendProducts ([177917354031751407391,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
