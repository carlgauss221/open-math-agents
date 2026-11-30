import Erdos1052Z11NearMixedFirstFartherCheck080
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

theorem modularFirstFartherHeads131Row8Fourth1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 (nearPrefixProducts 57541523965341613 40509232342592651263 [117845041088275939327,222800780807521697791,314422407899058274303])).drop 4).take 7).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,314422407899058274303)) = true := by
  decide +kernel

theorem modularFirstFartherHeads131Row8Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,314422407899058274303) = true := by
  unfold thresholdHeadCheck
  change ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 (nearPrefixProducts 57541523965341613 40509232342592651263 [117845041088275939327,222800780807521697791,314422407899058274303])).drop 0).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,314422407899058274303)) = true
  refine all_of_parent_slice modularFirstFartherHeads131Row8Fourth0 ?_
  change ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 (nearPrefixProducts 57541523965341613 40509232342592651263 [117845041088275939327,222800780807521697791,314422407899058274303])).drop 4).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,314422407899058274303)) = true
  refine all_of_parent_slice modularFirstFartherHeads131Row8Fourth1 ?_
  change ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 (nearPrefixProducts 57541523965341613 40509232342592651263 [117845041088275939327,222800780807521697791,314422407899058274303])).drop 11).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,314422407899058274303)) = true
  decide +kernel

theorem modularFirstFartherHeads131Checked :
    squareFirstFartherHeads131.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads131, List.all_cons, List.all_nil, modularFirstFartherHeads131Row0Complete, modularFirstFartherHeads131Row1Complete, modularFirstFartherHeads131Row2Complete, modularFirstFartherHeads131Row3Complete, modularFirstFartherHeads131Row4Complete, modularFirstFartherHeads131Row5Complete, modularFirstFartherHeads131Row6Complete, modularFirstFartherHeads131Row7Complete, modularFirstFartherHeads131Row8Complete, Bool.and_self]

theorem modularFirstFartherHeads132Row0Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,342821937246779184127) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,383634630657928331263) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,222800780807521697791,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,314422407899058274303,342821937246779184127) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row8Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,314422407899058274303,383634630657928331263) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row9Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,314422407899058274303,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row10Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,314422407899058274303,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row11Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,314422407899058274303,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row12Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,314422407899058274303,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row13Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,314422407899058274303,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row14Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,342821937246779184127,383634630657928331263) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row15Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,342821937246779184127,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row16Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,342821937246779184127,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row17Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,342821937246779184127,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row18Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,342821937246779184127,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row19Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,383634630657928331263,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row20Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,383634630657928331263,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row21Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,383634630657928331263,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row22Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,383634630657928331263,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Row23Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,383634630657928331263,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads132Checked :
    squareFirstFartherHeads132.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads132, List.all_cons, List.all_nil, modularFirstFartherHeads132Row0Complete, modularFirstFartherHeads132Row1Complete, modularFirstFartherHeads132Row2Complete, modularFirstFartherHeads132Row3Complete, modularFirstFartherHeads132Row4Complete, modularFirstFartherHeads132Row5Complete, modularFirstFartherHeads132Row6Complete, modularFirstFartherHeads132Row7Complete, modularFirstFartherHeads132Row8Complete, modularFirstFartherHeads132Row9Complete, modularFirstFartherHeads132Row10Complete, modularFirstFartherHeads132Row11Complete, modularFirstFartherHeads132Row12Complete, modularFirstFartherHeads132Row13Complete, modularFirstFartherHeads132Row14Complete, modularFirstFartherHeads132Row15Complete, modularFirstFartherHeads132Row16Complete, modularFirstFartherHeads132Row17Complete, modularFirstFartherHeads132Row18Complete, modularFirstFartherHeads132Row19Complete, modularFirstFartherHeads132Row20Complete, modularFirstFartherHeads132Row21Complete, modularFirstFartherHeads132Row22Complete, modularFirstFartherHeads132Row23Complete, Bool.and_self]

theorem modularFirstFartherHeads133Row0Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,487300670404803166207,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,487300670404803166207,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,487300670404803166207,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,498650091216252698623,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,498650091216252698623,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,498650091216252698623,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,527497616439822516223,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row8Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,527497616439822516223,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads133Row9Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (177917354031751407391,202913604079687311403,222800780807521697791) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
