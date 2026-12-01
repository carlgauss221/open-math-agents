import Erdos1052Z11NearEightLargeFirstNearCheck044Part00
import Erdos1052Z11NearEightLargeFirstNearCheck044Part01
import Erdos1052Z11NearEightLargeFirstNearCheck044Part02
import Erdos1052Z11NearEightLargeFirstNearCheck043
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

theorem nearEightLargeFirstNearBlock73Head4 :
    ((squareFirstNearHeads73.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock73Tail :
    (squareFirstNearHeads73.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock73 :
    squareFirstNearHeads73.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock73Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock73Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock73Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock73Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock73Head4
    (nearEightLargeFirstNearBlock73Tail)))))

theorem nearEightLargeFirstNearBlock74Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 8).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 18505519322966204489971 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock74Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock74Head0SplitS0SplitT1
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock74Head0SplitS0SplitT2
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeFirstNearBlock74Head0SplitS0SplitT3
    (nearEightLargeFirstNearBlock74Head0SplitS0SplitTail))))

theorem nearEightLargeFirstNearBlock74Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock74Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock74Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 30168330516741023596543 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 30168330516741023596543 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
