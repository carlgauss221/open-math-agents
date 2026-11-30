import Erdos1052Z11NearSquareSecondFartherCheck065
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

theorem squareSecondFartherHeads53Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,222800780807521697791,527497616439822516223) = true := by
  decide +kernel

theorem squareSecondFartherHeads53Checked :
    squareSecondFartherHeads53.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads53, List.all_cons, List.all_nil, squareSecondFartherHeads53Row0Complete, squareSecondFartherHeads53Row1Complete, squareSecondFartherHeads53Row2Complete, Bool.and_self]

theorem squareSecondFartherHeads54Row0Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (81018465710462545231,222800780807521697791,574669824898593973831) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
