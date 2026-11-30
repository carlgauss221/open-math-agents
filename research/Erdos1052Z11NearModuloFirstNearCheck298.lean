import Erdos1052Z11NearModuloFirstNearCheck297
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

theorem squareFirstNearHeads265Row22Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row23Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,648147725985517666303,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads265Checked :
    squareFirstNearHeads265.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads265, List.all_cons, List.all_nil, squareFirstNearHeads265Row0Complete, squareFirstNearHeads265Row1Complete, squareFirstNearHeads265Row2Complete, squareFirstNearHeads265Row3Complete, squareFirstNearHeads265Row4Complete, squareFirstNearHeads265Row5Complete, squareFirstNearHeads265Row6Complete, squareFirstNearHeads265Row7Complete, squareFirstNearHeads265Row8Complete, squareFirstNearHeads265Row9Complete, squareFirstNearHeads265Row10Complete, squareFirstNearHeads265Row11Complete, squareFirstNearHeads265Row12Complete, squareFirstNearHeads265Row13Complete, squareFirstNearHeads265Row14Complete, squareFirstNearHeads265Row15Complete, squareFirstNearHeads265Row16Complete, squareFirstNearHeads265Row17Complete, squareFirstNearHeads265Row18Complete, squareFirstNearHeads265Row19Complete, squareFirstNearHeads265Row20Complete, squareFirstNearHeads265Row21Complete, squareFirstNearHeads265Row22Complete, squareFirstNearHeads265Row23Complete, Bool.and_self]

theorem squareFirstNearHeads266Checked :
    squareFirstNearHeads266.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem squareFirstNearHeads267Checked :
    squareFirstNearHeads267.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
