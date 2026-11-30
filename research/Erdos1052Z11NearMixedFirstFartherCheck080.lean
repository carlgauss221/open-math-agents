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

theorem modularFirstFartherHeads131Row0Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,202913604079687311403,314422407899058274303) = true := by
  decide +kernel

theorem modularFirstFartherHeads131Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,202913604079687311403,342821937246779184127) = true := by
  decide +kernel

theorem modularFirstFartherHeads131Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,202913604079687311403,383634630657928331263) = true := by
  decide +kernel

theorem modularFirstFartherHeads131Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,202913604079687311403,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads131Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,202913604079687311403,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads131Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,202913604079687311403,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads131Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,202913604079687311403,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads131Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,202913604079687311403,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads131Row8Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 (nearPrefixProducts 57541523965341613 40509232342592651263 [117845041088275939327,222800780807521697791,314422407899058274303])).drop 0).take 4).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,314422407899058274303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
