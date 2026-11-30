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

theorem modularFirstFartherHeads63Row0Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,383634630657928331263,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,383634630657928331263,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,383634630657928331263,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,383634630657928331263,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,383634630657928331263,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,383634630657928331263,842465452428012702013) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,383634630657928331263,921302829984080986111) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,383634630657928331263,935394667426513682431) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row8Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,383634630657928331263,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row9Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,383634630657928331263,1197513616878056488663) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row10Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,487300670404803166207,498650091216252698623) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
