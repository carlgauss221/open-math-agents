import Erdos1052Z11NearEightLargeFirstNearCheck160Part00
import Erdos1052Z11NearEightLargeFirstNearCheck160Part01
import Erdos1052Z11NearEightLargeFirstNearCheck160Part02
import Erdos1052Z11NearEightLargeFirstNearCheck159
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

theorem nearEightLargeFirstNearBlock251Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock251Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock251Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock251Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 935394667426513682431 (extendProducts ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock251Head0SplitS3SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock251Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock251Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock251Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock251Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock251Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock251Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock251Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock251Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 ([383634630657928331263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock251Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 487300670404803166207, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock251Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock251Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock251Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock251Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock251Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock251Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstNearBlock251Head0SplitS6
    (nearEightLargeFirstNearBlock251Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock251Head0 :
    ((squareFirstNearHeads251.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads251.drop 0).take 1 = [(383634630657928331263, 487300670404803166207, 527497616439822516223)])
    nearEightLargeFirstNearBlock251Head0Split

theorem nearEightLargeFirstNearBlock251Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
