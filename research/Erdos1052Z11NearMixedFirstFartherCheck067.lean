import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem modularFirstFartherHeads119Row0Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,117845041088275939327,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads119Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,117845041088275939327,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads119Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,117845041088275939327,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads119Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,117845041088275939327,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads119Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,117845041088275939327,921302829984080986111) = true := by
  decide +kernel

theorem modularFirstFartherHeads119Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,117845041088275939327,935394667426513682431) = true := by
  decide +kernel

theorem modularFirstFartherHeads119Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,117845041088275939327,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads119Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,117845041088275939327,1197513616878056488663) = true := by
  decide +kernel

theorem modularFirstFartherHeads119Checked :
    squareFirstFartherHeads119.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads119, List.all_cons, List.all_nil, modularFirstFartherHeads119Row0Complete, modularFirstFartherHeads119Row1Complete, modularFirstFartherHeads119Row2Complete, modularFirstFartherHeads119Row3Complete, modularFirstFartherHeads119Row4Complete, modularFirstFartherHeads119Row5Complete, modularFirstFartherHeads119Row6Complete, modularFirstFartherHeads119Row7Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
