import Erdos1052Z11NearMixedFirstFartherCheck072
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

theorem modularFirstFartherHeads124Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,222800780807521697791,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,222800780807521697791,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,222800780807521697791,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,222800780807521697791,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,314422407899058274303,342821937246779184127) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row8Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,314422407899058274303,383634630657928331263) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row9Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,314422407899058274303,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row10Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,314422407899058274303,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row11Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,314422407899058274303,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row12Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,314422407899058274303,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row13Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,342821937246779184127,383634630657928331263) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row14Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,342821937246779184127,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row15Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,342821937246779184127,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row16Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,342821937246779184127,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row17Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,383634630657928331263,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row18Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,383634630657928331263,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row19Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,383634630657928331263,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row20Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,383634630657928331263,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row21Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,487300670404803166207,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row22Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,487300670404803166207,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Row23Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (111400390403704158943,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads124Checked :
    squareFirstFartherHeads124.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads124, List.all_cons, List.all_nil, modularFirstFartherHeads124Row0Complete, modularFirstFartherHeads124Row1Complete, modularFirstFartherHeads124Row2Complete, modularFirstFartherHeads124Row3Complete, modularFirstFartherHeads124Row4Complete, modularFirstFartherHeads124Row5Complete, modularFirstFartherHeads124Row6Complete, modularFirstFartherHeads124Row7Complete, modularFirstFartherHeads124Row8Complete, modularFirstFartherHeads124Row9Complete, modularFirstFartherHeads124Row10Complete, modularFirstFartherHeads124Row11Complete, modularFirstFartherHeads124Row12Complete, modularFirstFartherHeads124Row13Complete, modularFirstFartherHeads124Row14Complete, modularFirstFartherHeads124Row15Complete, modularFirstFartherHeads124Row16Complete, modularFirstFartherHeads124Row17Complete, modularFirstFartherHeads124Row18Complete, modularFirstFartherHeads124Row19Complete, modularFirstFartherHeads124Row20Complete, modularFirstFartherHeads124Row21Complete, modularFirstFartherHeads124Row22Complete, modularFirstFartherHeads124Row23Complete, Bool.and_self]

theorem modularFirstFartherHeads125Checked :
    squareFirstFartherHeads125.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

theorem modularFirstFartherHeads126Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 (nearPrefixProducts 57541523965341613 40509232342592651263 [117845041088275939327,177917354031751407391,202913604079687311403])).drop 0).take 2).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (117845041088275939327,177917354031751407391,202913604079687311403)) = true := by
  decide +kernel

theorem modularFirstFartherHeads126Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 (nearPrefixProducts 57541523965341613 40509232342592651263 [117845041088275939327,177917354031751407391,202913604079687311403])).drop 2).take 1).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (117845041088275939327,177917354031751407391,202913604079687311403)) = true := by
  decide +kernel

theorem modularFirstFartherHeads126Row0Fourth2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 (nearPrefixProducts 57541523965341613 40509232342592651263 [117845041088275939327,177917354031751407391,202913604079687311403])).drop 3).take 1).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (117845041088275939327,177917354031751407391,202913604079687311403)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
