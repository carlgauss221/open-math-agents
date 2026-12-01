import Erdos1052Z11NearEightLargeFirstNearCheck140Part00
import Erdos1052Z11NearEightLargeFirstNearCheck140Part01
import Erdos1052Z11NearEightLargeFirstNearCheck140Part02
import Erdos1052Z11NearEightLargeFirstNearCheck140Part03
import Erdos1052Z11NearEightLargeFirstNearCheck139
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

theorem nearEightLargeFirstNearBlock221Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 383634630657928331263, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock221Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock221Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock221Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock221Head1SplitS3
    (nearEightLargeFirstNearBlock221Head1SplitTail))))

theorem nearEightLargeFirstNearBlock221Head1 :
    ((squareFirstNearHeads221.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads221.drop 1).take 1 = [(314422407899058274303, 383634630657928331263, 921302829984080986111)])
    nearEightLargeFirstNearBlock221Head1Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
