import Erdos1052Z11NearMixedFirstFartherCheck055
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

theorem modularFirstFartherHeads110Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 (nearPrefixProducts 57541523965341613 40509232342592651263 [104485412229994807747,202913604079687311403,222800780807521697791])).drop 4).take 7).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,222800780807521697791)) = true := by
  decide +kernel

theorem modularFirstFartherHeads110Row0Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,222800780807521697791) = true := by
  unfold thresholdHeadCheck
  change ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 (nearPrefixProducts 57541523965341613 40509232342592651263 [104485412229994807747,202913604079687311403,222800780807521697791])).drop 0).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,222800780807521697791)) = true
  refine all_of_parent_slice modularFirstFartherHeads110Row0Fourth0 ?_
  change ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 (nearPrefixProducts 57541523965341613 40509232342592651263 [104485412229994807747,202913604079687311403,222800780807521697791])).drop 4).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,222800780807521697791)) = true
  refine all_of_parent_slice modularFirstFartherHeads110Row0Fourth1 ?_
  change ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 (nearPrefixProducts 57541523965341613 40509232342592651263 [104485412229994807747,202913604079687311403,222800780807521697791])).drop 11).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,222800780807521697791)) = true
  decide +kernel

theorem modularFirstFartherHeads110Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,314422407899058274303) = true := by
  decide +kernel

theorem modularFirstFartherHeads110Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,342821937246779184127) = true := by
  decide +kernel

theorem modularFirstFartherHeads110Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,383634630657928331263) = true := by
  decide +kernel

theorem modularFirstFartherHeads110Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads110Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads110Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads110Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads110Row8Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,842465452428012702013) = true := by
  decide +kernel

theorem modularFirstFartherHeads110Row9Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,202913604079687311403,921302829984080986111) = true := by
  decide +kernel

theorem modularFirstFartherHeads110Row10Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,222800780807521697791,314422407899058274303) = true := by
  decide +kernel

theorem modularFirstFartherHeads110Checked :
    squareFirstFartherHeads110.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads110, List.all_cons, List.all_nil, modularFirstFartherHeads110Row0Complete, modularFirstFartherHeads110Row1Complete, modularFirstFartherHeads110Row2Complete, modularFirstFartherHeads110Row3Complete, modularFirstFartherHeads110Row4Complete, modularFirstFartherHeads110Row5Complete, modularFirstFartherHeads110Row6Complete, modularFirstFartherHeads110Row7Complete, modularFirstFartherHeads110Row8Complete, modularFirstFartherHeads110Row9Complete, modularFirstFartherHeads110Row10Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
