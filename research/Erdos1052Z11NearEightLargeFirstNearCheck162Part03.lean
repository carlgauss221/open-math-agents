import Erdos1052Z11NearEightLargeFirstNearCheck162Part00
import Erdos1052Z11NearEightLargeFirstNearCheck162Part01
import Erdos1052Z11NearEightLargeFirstNearCheck162Part02
import Erdos1052Z11NearEightLargeFirstNearCheck161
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

theorem nearEightLargeFirstNearBlock254Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 935394667426513682431 ([383634630657928331263,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 935394667426513682431 ([383634630657928331263,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 935394667426513682431 ([383634630657928331263,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 935394667426513682431 ([383634630657928331263,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 935394667426513682431 ([383634630657928331263,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 935394667426513682431 ([383634630657928331263,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 498650091216252698623, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock254Head2SplitS0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock254Head2SplitS1
    (nearEightLargeFirstNearBlock254Head2SplitTail))

theorem nearEightLargeFirstNearBlock254Head2 :
    ((squareFirstNearHeads254.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads254.drop 2).take 1 = [(383634630657928331263, 498650091216252698623, 935394667426513682431)])
    nearEightLargeFirstNearBlock254Head2Split

theorem nearEightLargeFirstNearBlock254Head3 :
    ((squareFirstNearHeads254.drop 3).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head4SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head4SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 7).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head4SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head4SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock254Head4SplitS0SplitT0
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock254Head4SplitS0SplitT1
    (nearEightLargeFirstNearBlock254Head4SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock254Head4SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock254Head4SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
