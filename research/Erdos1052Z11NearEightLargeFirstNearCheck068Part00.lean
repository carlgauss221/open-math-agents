import Erdos1052Z11NearEightLargeFirstNearCheck067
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

theorem nearEightLargeFirstNearBlock110Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1684930904856882839551 ([177917354031751407391,487300670404803166207,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1684930904856882839551 ([177917354031751407391,487300670404803166207,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock110Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 487300670404803166207, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock110Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock110Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock110Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock110Head1SplitS3
    (nearEightLargeFirstNearBlock110Head1SplitTail))))

theorem nearEightLargeFirstNearBlock110Head1 :
    ((squareFirstNearHeads110.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads110.drop 1).take 1 = [(177917354031751407391, 487300670404803166207, 1684930904856882839551)])
    nearEightLargeFirstNearBlock110Head1Split

theorem nearEightLargeFirstNearBlock110Head2SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock110Head2SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock110Head2SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock110Head2SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock110Head2SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock110Head2SplitS0SplitT1
    (nearEightLargeFirstNearBlock110Head2SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock110Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock110Head2SplitS0Split)

theorem nearEightLargeFirstNearBlock110Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock110Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock110Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1729323243444820508671 ([177917354031751407391,487300670404803166207,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock110Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 487300670404803166207, 1729323243444820508671) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock110Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock110Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock110Head2SplitS2
    (nearEightLargeFirstNearBlock110Head2SplitTail)))

theorem nearEightLargeFirstNearBlock110Head2 :
    ((squareFirstNearHeads110.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads110.drop 2).take 1 = [(177917354031751407391, 487300670404803166207, 1729323243444820508671)])
    nearEightLargeFirstNearBlock110Head2Split

theorem nearEightLargeFirstNearBlock110Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1994594657339799240703 ([177917354031751407391,487300670404803166207,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1994594657339799240703 ([177917354031751407391,487300670404803166207,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock110Head3SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1994594657339799240703 ([177917354031751407391,487300670404803166207,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1994594657339799240703 ([177917354031751407391,487300670404803166207,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock110Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 487300670404803166207, 1994594657339799240703) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock110Head3SplitS0
    (nearEightLargeFirstNearBlock110Head3SplitTail)

theorem nearEightLargeFirstNearBlock110Head3 :
    ((squareFirstNearHeads110.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads110.drop 3).take 1 = [(177917354031751407391, 487300670404803166207, 1994594657339799240703)])
    nearEightLargeFirstNearBlock110Head3Split

theorem nearEightLargeFirstNearBlock110Head4 :
    ((squareFirstNearHeads110.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
