import Erdos1052Z11NearEightLargeFirstNearCheck078Part00
import Erdos1052Z11NearEightLargeFirstNearCheck078Part01
import Erdos1052Z11NearEightLargeFirstNearCheck078Part02
import Erdos1052Z11NearEightLargeFirstNearCheck077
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

theorem nearEightLargeFirstNearBlock125Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1729323243444820508671 ([177917354031751407391,527497616439822516223,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1729323243444820508671 ([177917354031751407391,527497616439822516223,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock125Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1729323243444820508671 ([177917354031751407391,527497616439822516223,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1729323243444820508671 ([177917354031751407391,527497616439822516223,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock125Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1729323243444820508671 ([177917354031751407391,527497616439822516223,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1729323243444820508671 ([177917354031751407391,527497616439822516223,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock125Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 527497616439822516223, 1729323243444820508671) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock125Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeFirstNearBlock125Head2SplitS1
    (nearEightLargeFirstNearBlock125Head2SplitTail))

theorem nearEightLargeFirstNearBlock125Head2 :
    ((squareFirstNearHeads125.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads125.drop 2).take 1 = [(177917354031751407391, 527497616439822516223, 1729323243444820508671)])
    nearEightLargeFirstNearBlock125Head2Split

theorem nearEightLargeFirstNearBlock125Head3 :
    ((squareFirstNearHeads125.drop 3).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock125Head4 :
    ((squareFirstNearHeads125.drop 6).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock125Tail :
    (squareFirstNearHeads125.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock125 :
    squareFirstNearHeads125.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock125Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock125Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock125Head2
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstNearBlock125Head3
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock125Head4
    (nearEightLargeFirstNearBlock125Tail)))))

theorem nearEightLargeFirstNearBlock126Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 1994594657339799240703 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 1994594657339799240703 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
