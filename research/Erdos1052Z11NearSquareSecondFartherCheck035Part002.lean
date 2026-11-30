import Erdos1052Z11NearSquareSecondFartherCheck035Part000
import Erdos1052Z11NearSquareSecondFartherCheck035Part001
import Erdos1052Z11NearSquareSecondFartherCheck034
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

theorem squareSecondFartherHeads27Row6Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,177917354031751407391,1197513616878056488663) = true := by
  decide +kernel

theorem squareSecondFartherHeads27Row7Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,177917354031751407391,1360574061077725959937) = true := by
  decide +kernel

theorem squareSecondFartherHeads27Checked :
    squareSecondFartherHeads27.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads27, List.all_cons, List.all_nil, squareSecondFartherHeads27Row0Complete, squareSecondFartherHeads27Row1Complete, squareSecondFartherHeads27Row2Complete, squareSecondFartherHeads27Row3Complete, squareSecondFartherHeads27Row4Complete, squareSecondFartherHeads27Row5Complete, squareSecondFartherHeads27Row6Complete, squareSecondFartherHeads27Row7Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
