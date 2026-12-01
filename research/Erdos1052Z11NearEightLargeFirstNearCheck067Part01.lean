import Erdos1052Z11NearEightLargeFirstNearCheck067Part00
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

theorem nearEightLargeFirstNearBlock109Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock109Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock109Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock109Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock109Head0SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock109Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock109Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock109Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock109Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock109Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock109Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock109Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock109Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock109Head0SplitS3SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock109Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock109Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock109Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock109Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock109Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock109Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock109Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock109Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 487300670404803166207, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock109Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock109Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock109Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock109Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock109Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock109Head0SplitS5
    (nearEightLargeFirstNearBlock109Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock109Head0 :
    ((squareFirstNearHeads109.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads109.drop 0).take 1 = [(177917354031751407391, 487300670404803166207, 1534538522631621049663)])
    nearEightLargeFirstNearBlock109Head0Split

theorem nearEightLargeFirstNearBlock109Tail :
    (squareFirstNearHeads109.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock109 :
    squareFirstNearHeads109.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock109Head0
    (nearEightLargeFirstNearBlock109Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
