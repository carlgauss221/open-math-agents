import Erdos1052Z11NearEightLargeFirstNearCheck165Part00
import Erdos1052Z11NearEightLargeFirstNearCheck165Part01
import Erdos1052Z11NearEightLargeFirstNearCheck165Part02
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

theorem nearEightLargeFirstNearBlock259Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 842465452428012702013 ([421232720687428272127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 842465452428012702013 ([421232720687428272127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 842465452428012702013 ([421232720687428272127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 842465452428012702013 ([421232720687428272127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 842465452428012702013 ([421232720687428272127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 842465452428012702013 ([421232720687428272127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (421232720687428272127, 487300670404803166207, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock259Head2SplitS0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock259Head2SplitS1
    (nearEightLargeFirstNearBlock259Head2SplitTail))

theorem nearEightLargeFirstNearBlock259Head2 :
    ((squareFirstNearHeads259.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads259.drop 2).take 1 = [(421232720687428272127, 487300670404803166207, 842465452428012702013)])
    nearEightLargeFirstNearBlock259Head2Split

theorem nearEightLargeFirstNearBlock259Head3 :
    ((squareFirstNearHeads259.drop 3).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head4SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head4SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head4SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head4SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head4SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock259Head4SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock259Head4SplitS1SplitT1
    (nearEightLargeFirstNearBlock259Head4SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock259Head4SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock259Head4SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
