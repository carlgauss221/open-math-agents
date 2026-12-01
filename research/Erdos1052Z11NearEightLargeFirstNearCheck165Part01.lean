import Erdos1052Z11NearEightLargeFirstNearCheck165Part00
import Erdos1052Z11NearEightLargeFirstNearCheck164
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

theorem nearEightLargeFirstNearBlock258Head2SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 527497616439822516223 ([421232720687428272127,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 527497616439822516223 ([421232720687428272127,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock258Head2SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 527497616439822516223 ([421232720687428272127,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 527497616439822516223 ([421232720687428272127,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock258Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 527497616439822516223 ([421232720687428272127,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 527497616439822516223 ([421232720687428272127,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock258Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (421232720687428272127, 487300670404803166207, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock258Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock258Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock258Head2SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock258Head2SplitS3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstNearBlock258Head2SplitS4
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstNearBlock258Head2SplitS5
    (nearEightLargeFirstNearBlock258Head2SplitTail))))))

theorem nearEightLargeFirstNearBlock258Head2 :
    ((squareFirstNearHeads258.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads258.drop 6).take 1 = [(421232720687428272127, 487300670404803166207, 527497616439822516223)])
    nearEightLargeFirstNearBlock258Head2Split

theorem nearEightLargeFirstNearBlock258Tail :
    (squareFirstNearHeads258.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock258 :
    squareFirstNearHeads258.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock258Head0
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock258Head1
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock258Head2
    (nearEightLargeFirstNearBlock258Tail)))

theorem nearEightLargeFirstNearBlock259Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
