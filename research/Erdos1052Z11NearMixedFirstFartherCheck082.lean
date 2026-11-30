import Erdos1052Z11NearMixedFirstFartherCheck081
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

theorem modularFirstFartherHeads133Row10Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,202913604079687311403,314422407899058274303) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row11Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,202913604079687311403,342821937246779184127) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row12Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,202913604079687311403,383634630657928331263) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row13Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,202913604079687311403,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row14Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,202913604079687311403,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row15Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,202913604079687311403,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row16Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,202913604079687311403,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row17Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,202913604079687311403,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row18Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,222800780807521697791,314422407899058274303) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row19Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,222800780807521697791,342821937246779184127) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row20Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,222800780807521697791,383634630657928331263) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row21Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,222800780807521697791,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row22Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,222800780807521697791,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row23Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,222800780807521697791,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Checked :
    squareFirstFartherHeads133.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads133, List.all_cons, List.all_nil, modularFirstFartherHeads133Row0Complete, modularFirstFartherHeads133Row1Complete, modularFirstFartherHeads133Row2Complete, modularFirstFartherHeads133Row3Complete, modularFirstFartherHeads133Row4Complete, modularFirstFartherHeads133Row5Complete, modularFirstFartherHeads133Row6Complete, modularFirstFartherHeads133Row7Complete, modularFirstFartherHeads133Row8Complete, modularFirstFartherHeads133Row9Complete, modularFirstFartherHeads133Row10Complete, modularFirstFartherHeads133Row11Complete, modularFirstFartherHeads133Row12Complete, modularFirstFartherHeads133Row13Complete, modularFirstFartherHeads133Row14Complete, modularFirstFartherHeads133Row15Complete, modularFirstFartherHeads133Row16Complete, modularFirstFartherHeads133Row17Complete, modularFirstFartherHeads133Row18Complete, modularFirstFartherHeads133Row19Complete, modularFirstFartherHeads133Row20Complete, modularFirstFartherHeads133Row21Complete, modularFirstFartherHeads133Row22Complete, modularFirstFartherHeads133Row23Complete, Bool.and_self]

theorem modularFirstFartherHeads134Checked :
    squareFirstFartherHeads134.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

theorem modularFirstFartherHeads135Checked :
    squareFirstFartherHeads135.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

theorem modularFirstFartherHeads136Checked :
    squareFirstFartherHeads136.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
