import Erdos1052Z11NearSquareSecondFartherCheck081Part000
import Erdos1052Z11NearSquareSecondFartherCheck081Part001
import Erdos1052Z11NearSquareSecondFartherCheck080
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

theorem squareSecondFartherHeads65Row7Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (117845041088275939327,202913604079687311403,648147725985517666303) = true := by
  decide +kernel

theorem squareSecondFartherHeads65Checked :
    squareSecondFartherHeads65.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads65, List.all_cons, List.all_nil, squareSecondFartherHeads65Row0Complete, squareSecondFartherHeads65Row1Complete, squareSecondFartherHeads65Row2Complete, squareSecondFartherHeads65Row3Complete, squareSecondFartherHeads65Row4Complete, squareSecondFartherHeads65Row5Complete, squareSecondFartherHeads65Row6Complete, squareSecondFartherHeads65Row7Complete, Bool.and_self]

theorem squareSecondFartherHeads66Row0Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (117845041088275939327,222800780807521697791,314422407899058274303) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
