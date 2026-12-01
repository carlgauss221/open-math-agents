import Erdos1052Z11NearEightLargeFirstNearCheck097Part00
import Erdos1052Z11NearEightLargeFirstNearCheck097Part01
import Erdos1052Z11NearEightLargeFirstNearCheck097Part02
import Erdos1052Z11NearEightLargeFirstNearCheck097Part03
import Erdos1052Z11NearEightLargeFirstNearCheck096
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

theorem nearEightLargeFirstNearBlock154Head0SplitS9SplitT5 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 60336660955433136406351 (extendProducts ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 60336660955433136406351)).drop 13).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 60336660955433136406351 (extendProducts ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 60336660955433136406351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock154Head0SplitS9SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 60336660955433136406351 (extendProducts ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 60336660955433136406351)).drop 17).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 60336660955433136406351 (extendProducts ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 60336660955433136406351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock154Head0SplitS9Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 60336660955433136406351 (extendProducts ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 60336660955433136406351) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock154Head0SplitS9SplitT0
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock154Head0SplitS9SplitT1
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock154Head0SplitS9SplitT2
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstNearBlock154Head0SplitS9SplitT3
    (all_of_parent_slice (i := 9) (k := 4) nearEightLargeFirstNearBlock154Head0SplitS9SplitT4
    (all_of_parent_slice (i := 13) (k := 4) nearEightLargeFirstNearBlock154Head0SplitS9SplitT5
    (nearEightLargeFirstNearBlock154Head0SplitS9SplitTail))))))

theorem nearEightLargeFirstNearBlock154Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 14).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 ([222800780807521697791,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 14).take 1 = [60336660955433136406351])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock154Head0SplitS9Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
