import Erdos1052Z11NearMixedFirstFartherCheck003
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

theorem modularFirstFartherHeads66Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,104485412229994807747,1371287748987116736511) = true := by
  decide +kernel

theorem modularFirstFartherHeads66Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,104485412229994807747,1534538522631621049663) = true := by
  decide +kernel

theorem modularFirstFartherHeads66Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,104485412229994807747,1545350439897193424527) = true := by
  decide +kernel

theorem modularFirstFartherHeads66Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,104485412229994807747,1684930904856882839551) = true := by
  decide +kernel

theorem modularFirstFartherHeads66Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,104485412229994807747,1729323243444820508671) = true := by
  decide +kernel

theorem modularFirstFartherHeads66Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,104485412229994807747,1994594657339799240703) = true := by
  decide +kernel

theorem modularFirstFartherHeads66Row8Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,104485412229994807747,2450808588881491496767) = true := by
  decide +kernel

theorem modularFirstFartherHeads66Row9Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,104485412229994807747,3011361496229313396223) = true := by
  decide +kernel

theorem modularFirstFartherHeads66Checked :
    squareFirstFartherHeads66.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads66, List.all_cons, List.all_nil, modularFirstFartherHeads66Row0Complete, modularFirstFartherHeads66Row1Complete, modularFirstFartherHeads66Row2Complete, modularFirstFartherHeads66Row3Complete, modularFirstFartherHeads66Row4Complete, modularFirstFartherHeads66Row5Complete, modularFirstFartherHeads66Row6Complete, modularFirstFartherHeads66Row7Complete, modularFirstFartherHeads66Row8Complete, modularFirstFartherHeads66Row9Complete, Bool.and_self]

theorem modularFirstFartherHeads67Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 (nearPrefixProducts 57541523965341613 40509232342592651263 [81018465710462545231,111400390403704158943,383634630657928331263])).drop 0).take 3).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (81018465710462545231,111400390403704158943,383634630657928331263)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
