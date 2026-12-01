import Erdos1052Z11NearEightLargeFirstNearCheck146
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

theorem nearEightLargeFirstNearBlock230Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 648147725985517666303 ([314422407899058274303,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 648147725985517666303 ([314422407899058274303,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 648147725985517666303 ([314422407899058274303,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 648147725985517666303 ([314422407899058274303,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock230Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock230Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock230Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock230Head1SplitS3
    (nearEightLargeFirstNearBlock230Head1SplitTail))))

theorem nearEightLargeFirstNearBlock230Head1 :
    ((squareFirstNearHeads230.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads230.drop 4).take 1 = [(314422407899058274303, 574669824898593973831, 648147725985517666303)])
    nearEightLargeFirstNearBlock230Head1Split

theorem nearEightLargeFirstNearBlock230Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 842465452428012702013 ([314422407899058274303,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 842465452428012702013 ([314422407899058274303,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 842465452428012702013 ([314422407899058274303,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 842465452428012702013 ([314422407899058274303,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 842465452428012702013 ([314422407899058274303,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 842465452428012702013 ([314422407899058274303,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 574669824898593973831, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock230Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock230Head2SplitS1
    (nearEightLargeFirstNearBlock230Head2SplitTail))

theorem nearEightLargeFirstNearBlock230Head2 :
    ((squareFirstNearHeads230.drop 5).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads230.drop 5).take 1 = [(314422407899058274303, 574669824898593973831, 842465452428012702013)])
    nearEightLargeFirstNearBlock230Head2Split

theorem nearEightLargeFirstNearBlock230Head3 :
    ((squareFirstNearHeads230.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
