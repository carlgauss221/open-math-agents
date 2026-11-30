import Erdos1052Z11NearSquareFirstFartherCheck068
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem squareFirstFartherHeads55Row2Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,202913604079687311403,527497616439822516223) = true := by
  decide +kernel

theorem squareFirstFartherHeads55Row3Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,202913604079687311403,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstFartherHeads55Checked :
    squareFirstFartherHeads55.all (squareHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads55, List.all_cons, List.all_nil, squareFirstFartherHeads55Row0Complete, squareFirstFartherHeads55Row1Complete, squareFirstFartherHeads55Row2Complete, squareFirstFartherHeads55Row3Complete, Bool.and_self]

theorem squareFirstFartherHeads56Checked :
    squareFirstFartherHeads56.all (squareHeadCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

theorem squareFirstFartherHeads57Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 (nearPrefixProducts 57541523965341613 40509232342592651263 [70243201813508792023,222800780807521697791,342821937246779184127])).drop 0).take 1).all (squareHeadFourthCheck 57541523965341613 40509232342592651263 (70243201813508792023,222800780807521697791,342821937246779184127)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
