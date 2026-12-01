import Erdos1052Z11NearEightLargeFirstNearCheck164Part00
import Erdos1052Z11NearEightLargeFirstNearCheck164Part01
import Erdos1052Z11NearEightLargeFirstNearCheck163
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

theorem nearEightLargeFirstNearBlock257Head0 :
    ((squareFirstNearHeads257.drop 0).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock257Head1 :
    ((squareFirstNearHeads257.drop 6).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock257Head2 :
    ((squareFirstNearHeads257.drop 12).take 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock257Tail :
    (squareFirstNearHeads257.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock257 :
    squareFirstNearHeads257.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock257Head0
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock257Head1
    (all_of_parent_slice (i := 12) (k := 12) nearEightLargeFirstNearBlock257Head2
    (nearEightLargeFirstNearBlock257Tail)))

theorem nearEightLargeFirstNearBlock258Head0 :
    ((squareFirstNearHeads258.drop 0).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock258Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock258Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock258Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock258Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock258Head1SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock258Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock258Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock258Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [527497616439822516223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock258Head1SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
