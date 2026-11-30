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

theorem modularFirstFartherHeads82Row0Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,935394667426513682431) = true := by
  decide +kernel

theorem modularFirstFartherHeads82Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads82Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,1197513616878056488663) = true := by
  decide +kernel

theorem modularFirstFartherHeads82Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,1371287748987116736511) = true := by
  decide +kernel

theorem modularFirstFartherHeads82Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,1534538522631621049663) = true := by
  decide +kernel

theorem modularFirstFartherHeads82Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,1545350439897193424527) = true := by
  decide +kernel

theorem modularFirstFartherHeads82Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,1684930904856882839551) = true := by
  decide +kernel

theorem modularFirstFartherHeads82Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,1729323243444820508671) = true := by
  decide +kernel

theorem modularFirstFartherHeads82Row8Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,1994594657339799240703) = true := by
  decide +kernel

theorem modularFirstFartherHeads82Row9Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,117845041088275939327,2450808588881491496767) = true := by
  decide +kernel

theorem modularFirstFartherHeads82Checked :
    squareFirstFartherHeads82.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads82, List.all_cons, List.all_nil, modularFirstFartherHeads82Row0Complete, modularFirstFartherHeads82Row1Complete, modularFirstFartherHeads82Row2Complete, modularFirstFartherHeads82Row3Complete, modularFirstFartherHeads82Row4Complete, modularFirstFartherHeads82Row5Complete, modularFirstFartherHeads82Row6Complete, modularFirstFartherHeads82Row7Complete, modularFirstFartherHeads82Row8Complete, modularFirstFartherHeads82Row9Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
