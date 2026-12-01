import Erdos1052Z11NearEightLargeFirstNearCheck159Part00
import Erdos1052Z11NearEightLargeFirstNearCheck159Part01
import Erdos1052Z11NearEightLargeFirstNearCheck159Part02
import Erdos1052Z11NearEightLargeFirstNearCheck158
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

theorem nearEightLargeFirstNearBlock250Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 935394667426513682431 ([383634630657928331263,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 935394667426513682431 ([383634630657928331263,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 935394667426513682431 ([383634630657928331263,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 935394667426513682431 ([383634630657928331263,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 421232720687428272127, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock250Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock250Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock250Head1SplitS2
    (nearEightLargeFirstNearBlock250Head1SplitTail)))

theorem nearEightLargeFirstNearBlock250Head1 :
    ((squareFirstNearHeads250.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads250.drop 1).take 1 = [(383634630657928331263, 421232720687428272127, 935394667426513682431)])
    nearEightLargeFirstNearBlock250Head1Split

theorem nearEightLargeFirstNearBlock250Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 942757631008264484863 ([383634630657928331263,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 942757631008264484863 ([383634630657928331263,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 942757631008264484863 ([383634630657928331263,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 942757631008264484863 ([383634630657928331263,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 942757631008264484863 ([383634630657928331263,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 942757631008264484863 ([383634630657928331263,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 421232720687428272127, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock250Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstNearBlock250Head2SplitS1
    (nearEightLargeFirstNearBlock250Head2SplitTail))

theorem nearEightLargeFirstNearBlock250Head2 :
    ((squareFirstNearHeads250.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads250.drop 2).take 1 = [(383634630657928331263, 421232720687428272127, 942757631008264484863)])
    nearEightLargeFirstNearBlock250Head2Split

theorem nearEightLargeFirstNearBlock250Head3 :
    ((squareFirstNearHeads250.drop 3).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head4SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head4SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head4SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock250Head4SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 527497616439822516223) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock250Head4SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock250Head4SplitS0SplitT1
    (nearEightLargeFirstNearBlock250Head4SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock250Head4SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 ([383634630657928331263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [527497616439822516223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock250Head4SplitS0Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
