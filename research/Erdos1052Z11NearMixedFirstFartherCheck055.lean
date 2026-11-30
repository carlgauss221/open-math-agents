import Erdos1052Z11NearMixedFirstFartherCheck054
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

theorem modularFirstFartherHeads109Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,177917354031751407391,342821937246779184127) = true := by
  decide +kernel

theorem modularFirstFartherHeads109Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,177917354031751407391,383634630657928331263) = true := by
  decide +kernel

theorem modularFirstFartherHeads109Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,177917354031751407391,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads109Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,177917354031751407391,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads109Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,177917354031751407391,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads109Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,177917354031751407391,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads109Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,177917354031751407391,842465452428012702013) = true := by
  decide +kernel

theorem modularFirstFartherHeads109Row8Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,177917354031751407391,921302829984080986111) = true := by
  decide +kernel

theorem modularFirstFartherHeads109Row9Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,177917354031751407391,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads109Checked :
    squareFirstFartherHeads109.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads109, List.all_cons, List.all_nil, modularFirstFartherHeads109Row0Complete, modularFirstFartherHeads109Row1Complete, modularFirstFartherHeads109Row2Complete, modularFirstFartherHeads109Row3Complete, modularFirstFartherHeads109Row4Complete, modularFirstFartherHeads109Row5Complete, modularFirstFartherHeads109Row6Complete, modularFirstFartherHeads109Row7Complete, modularFirstFartherHeads109Row8Complete, modularFirstFartherHeads109Row9Complete, Bool.and_self]

theorem modularFirstFartherHeads110Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 (nearPrefixProducts 57541523965341613 40509232342592651263 [104485412229994807747,202913604079687311403,222800780807521697791])).drop 0).take 4).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,222800780807521697791)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
