import Erdos1052Z11NearSquareSecondFartherCheck061
import Erdos1052Z11NearSquareSecondFartherHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearSquareTraversal
  (squareProfileCheck squareHeadCheck squareHeadFourthCheck squareAtFifth squareAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareSecondFartherHeads50Row1Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,527497616439822516223) = true := by
  decide +kernel

theorem squareSecondFartherHeads50Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,574669824898593973831) = true := by
  decide +kernel

theorem squareSecondFartherHeads50Row3Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,648147725985517666303) = true := by
  decide +kernel

theorem squareSecondFartherHeads50Checked :
    squareSecondFartherHeads50.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads50, List.all_cons, List.all_nil, squareSecondFartherHeads50Row0Complete, squareSecondFartherHeads50Row1Complete, squareSecondFartherHeads50Row2Complete, squareSecondFartherHeads50Row3Complete, Bool.and_self]

theorem squareSecondFartherHeads51Row0Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,891203123142730227457) = true := by
  decide +kernel

theorem squareSecondFartherHeads51Row1Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,921302829984080986111) = true := by
  decide +kernel

theorem squareSecondFartherHeads51Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads51Row3Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads51Row4Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,1197513616878056488663) = true := by
  decide +kernel

theorem squareSecondFartherHeads51Row5Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,177917354031751407391,1371287748987116736511) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
