import Erdos1052Z11NearSquareSecondFartherCheck041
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

theorem squareSecondFartherHeads32Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,222800780807521697791,574669824898593973831) = true := by
  decide +kernel

theorem squareSecondFartherHeads32Checked :
    squareSecondFartherHeads32.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads32, List.all_cons, List.all_nil, squareSecondFartherHeads32Row0Complete, squareSecondFartherHeads32Row1Complete, squareSecondFartherHeads32Row2Complete, Bool.and_self]

theorem squareSecondFartherHeads33Row0Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,222800780807521697791,648147725985517666303) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
