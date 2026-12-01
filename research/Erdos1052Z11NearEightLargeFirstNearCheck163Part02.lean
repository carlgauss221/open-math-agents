import Erdos1052Z11NearEightLargeFirstNearCheck163Part00
import Erdos1052Z11NearEightLargeFirstNearCheck163Part01
import Erdos1052Z11NearEightLargeFirstNearCheck162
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

theorem nearEightLargeFirstNearBlock255Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 842465452428012702013 ([383634630657928331263,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 842465452428012702013 ([383634630657928331263,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 842465452428012702013 ([383634630657928331263,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 842465452428012702013 ([383634630657928331263,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 842465452428012702013 ([383634630657928331263,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 842465452428012702013 ([383634630657928331263,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 842465452428012702013 ([383634630657928331263,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 842465452428012702013 ([383634630657928331263,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 527497616439822516223, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock255Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock255Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock255Head1SplitS2
    (nearEightLargeFirstNearBlock255Head1SplitTail)))

theorem nearEightLargeFirstNearBlock255Head1 :
    ((squareFirstNearHeads255.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads255.drop 1).take 1 = [(383634630657928331263, 527497616439822516223, 842465452428012702013)])
    nearEightLargeFirstNearBlock255Head1Split

theorem nearEightLargeFirstNearBlock255Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 921302829984080986111 ([383634630657928331263,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 921302829984080986111 ([383634630657928331263,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 921302829984080986111 ([383634630657928331263,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 921302829984080986111 ([383634630657928331263,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 921302829984080986111 ([383634630657928331263,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 921302829984080986111 ([383634630657928331263,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 527497616439822516223, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock255Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock255Head2SplitS1
    (nearEightLargeFirstNearBlock255Head2SplitTail))

theorem nearEightLargeFirstNearBlock255Head2 :
    ((squareFirstNearHeads255.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads255.drop 2).take 1 = [(383634630657928331263, 527497616439822516223, 921302829984080986111)])
    nearEightLargeFirstNearBlock255Head2Split

theorem nearEightLargeFirstNearBlock255Head3 :
    ((squareFirstNearHeads255.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
