import Erdos1052Z11NearSquareFirstFartherCheck076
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

theorem squareFirstFartherHeads61Row1Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,222800780807521697791,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstFartherHeads61Row2Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,222800780807521697791,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstFartherHeads61Row3Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,222800780807521697791,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstFartherHeads61Checked :
    squareFirstFartherHeads61.all (squareHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads61, List.all_cons, List.all_nil, squareFirstFartherHeads61Row0Complete, squareFirstFartherHeads61Row1Complete, squareFirstFartherHeads61Row2Complete, squareFirstFartherHeads61Row3Complete, Bool.and_self]

theorem squareFirstFartherHeads62Row0Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,222800780807521697791,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstFartherHeads62Row1Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,222800780807521697791,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstFartherHeads62Row2Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,222800780807521697791,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstFartherHeads62Row3Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,222800780807521697791,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstFartherHeads62Row4Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,222800780807521697791,1360574061077725959937) = true := by
  decide +kernel

theorem squareFirstFartherHeads62Row5Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,222800780807521697791,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstFartherHeads62Row6Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,222800780807521697791,1534538522631621049663) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
