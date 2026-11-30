import Erdos1052Z11NearMixedFirstFartherCheck009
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

theorem modularFirstFartherHeads72Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,111400390403704158943,1371287748987116736511) = true := by
  decide +kernel

theorem modularFirstFartherHeads72Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,111400390403704158943,1534538522631621049663) = true := by
  decide +kernel

theorem modularFirstFartherHeads72Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,111400390403704158943,1545350439897193424527) = true := by
  decide +kernel

theorem modularFirstFartherHeads72Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,111400390403704158943,1684930904856882839551) = true := by
  decide +kernel

theorem modularFirstFartherHeads72Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,111400390403704158943,1729323243444820508671) = true := by
  decide +kernel

theorem modularFirstFartherHeads72Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,111400390403704158943,1994594657339799240703) = true := by
  decide +kernel

theorem modularFirstFartherHeads72Row8Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,111400390403704158943,2721148123422585257983) = true := by
  decide +kernel

theorem modularFirstFartherHeads72Row9Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,111400390403704158943,3011361496229313396223) = true := by
  decide +kernel

theorem modularFirstFartherHeads72Checked :
    squareFirstFartherHeads72.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads72, List.all_cons, List.all_nil, modularFirstFartherHeads72Row0Complete, modularFirstFartherHeads72Row1Complete, modularFirstFartherHeads72Row2Complete, modularFirstFartherHeads72Row3Complete, modularFirstFartherHeads72Row4Complete, modularFirstFartherHeads72Row5Complete, modularFirstFartherHeads72Row6Complete, modularFirstFartherHeads72Row7Complete, modularFirstFartherHeads72Row8Complete, modularFirstFartherHeads72Row9Complete, Bool.and_self]

theorem modularFirstFartherHeads73Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 (nearPrefixProducts 57541523965341613 40509232342592651263 [81018465710462545231,117845041088275939327,314422407899058274303])).drop 0).take 2).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,314422407899058274303)) = true := by
  decide +kernel

theorem modularFirstFartherHeads73Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 (nearPrefixProducts 57541523965341613 40509232342592651263 [81018465710462545231,117845041088275939327,314422407899058274303])).drop 2).take 1).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,314422407899058274303)) = true := by
  decide +kernel

theorem modularFirstFartherHeads73Row0Fourth2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 (nearPrefixProducts 57541523965341613 40509232342592651263 [81018465710462545231,117845041088275939327,314422407899058274303])).drop 3).take 2).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,314422407899058274303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
