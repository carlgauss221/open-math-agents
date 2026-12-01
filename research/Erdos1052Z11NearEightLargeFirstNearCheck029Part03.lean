import Erdos1052Z11NearEightLargeFirstNearCheck029Part00
import Erdos1052Z11NearEightLargeFirstNearCheck029Part01
import Erdos1052Z11NearEightLargeFirstNearCheck029Part02
import Erdos1052Z11NearEightLargeFirstNearCheck028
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

theorem nearEightLargeFirstNearBlock47Tail :
    (squareFirstNearHeads47.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock47 :
    squareFirstNearHeads47.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock47Head0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock47Head1
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock47Head2
    (nearEightLargeFirstNearBlock47Tail)))

theorem nearEightLargeFirstNearBlock48Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock48Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock48Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 4).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock48Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock48Head0SplitS0SplitT4 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 9).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock48Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 17).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock48Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock48Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock48Head0SplitS0SplitT1
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock48Head0SplitS0SplitT2
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock48Head0SplitS0SplitT3
    (all_of_parent_slice (i := 9) (k := 8) nearEightLargeFirstNearBlock48Head0SplitS0SplitT4
    (nearEightLargeFirstNearBlock48Head0SplitS0SplitTail)))))

theorem nearEightLargeFirstNearBlock48Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [39212932150208625594367])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock48Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
