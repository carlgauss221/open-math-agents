import Erdos1052Z11NearMixedFirstFartherCheck077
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

theorem modularFirstFartherHeads128Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,177917354031751407391,342821937246779184127) = true := by
  decide +kernel

theorem modularFirstFartherHeads128Checked :
    squareFirstFartherHeads128.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads128, List.all_cons, List.all_nil, modularFirstFartherHeads128Row0Complete, modularFirstFartherHeads128Row1Complete, Bool.and_self]

theorem modularFirstFartherHeads129Row0Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,177917354031751407391,383634630657928331263) = true := by
  decide +kernel

theorem modularFirstFartherHeads129Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,177917354031751407391,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads129Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,177917354031751407391,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads129Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,177917354031751407391,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads129Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,177917354031751407391,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads129Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,177917354031751407391,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads129Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (117845041088275939327,177917354031751407391,842465452428012702013) = true := by
  decide +kernel

theorem modularFirstFartherHeads129Checked :
    squareFirstFartherHeads129.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads129, List.all_cons, List.all_nil, modularFirstFartherHeads129Row0Complete, modularFirstFartherHeads129Row1Complete, modularFirstFartherHeads129Row2Complete, modularFirstFartherHeads129Row3Complete, modularFirstFartherHeads129Row4Complete, modularFirstFartherHeads129Row5Complete, modularFirstFartherHeads129Row6Complete, Bool.and_self]

theorem modularFirstFartherHeads130Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 (nearPrefixProducts 57541523965341613 40509232342592651263 [117845041088275939327,202913604079687311403,222800780807521697791])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (117845041088275939327,202913604079687311403,222800780807521697791)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
