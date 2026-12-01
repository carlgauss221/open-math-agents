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

theorem nearEightLargeFirstNearBlock254Head4SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head4SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head4SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 12).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head4SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 527497616439822516223, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock254Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock254Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock254Head4SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock254Head4SplitS3
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstNearBlock254Head4SplitS4
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock254Head4SplitS5
    (nearEightLargeFirstNearBlock254Head4SplitTail))))))

theorem nearEightLargeFirstNearBlock254Head4 :
    ((squareFirstNearHeads254.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads254.drop 10).take 1 = [(383634630657928331263, 527497616439822516223, 574669824898593973831)])
    nearEightLargeFirstNearBlock254Head4Split

theorem nearEightLargeFirstNearBlock254Tail :
    (squareFirstNearHeads254.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254 :
    squareFirstNearHeads254.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock254Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock254Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock254Head2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock254Head3
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock254Head4
    (nearEightLargeFirstNearBlock254Tail)))))

theorem nearEightLargeFirstNearBlock255Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 3).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock255Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeFirstNearBlock255Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock255Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock255Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 648147725985517666303 ([383634630657928331263,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock255Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
