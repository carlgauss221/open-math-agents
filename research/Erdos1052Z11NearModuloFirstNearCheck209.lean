import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareFirstNearHeads176Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 (nearPrefixProducts 57541523965341613 25364273089539473407 [222800780807521697791,421232720687428272127,527497616439822516223])).drop 1).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (222800780807521697791,421232720687428272127,527497616439822516223)) = true := by
  decide +kernel

theorem squareFirstNearHeads176Row0Fourth2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 (nearPrefixProducts 57541523965341613 25364273089539473407 [222800780807521697791,421232720687428272127,527497616439822516223])).drop 2).take 2).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (222800780807521697791,421232720687428272127,527497616439822516223)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
