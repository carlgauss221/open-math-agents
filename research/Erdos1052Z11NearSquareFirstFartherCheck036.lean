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

theorem squareFirstFartherHeads33Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 (nearPrefixProducts 57541523965341613 40509232342592651263 [70243201813508792023,111400390403704158943,1994594657339799240703])).drop 0).take 2).all (squareHeadFourthCheck 57541523965341613 40509232342592651263 (70243201813508792023,111400390403704158943,1994594657339799240703)) = true := by
  decide +kernel

theorem squareFirstFartherHeads33Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 (nearPrefixProducts 57541523965341613 40509232342592651263 [70243201813508792023,111400390403704158943,1994594657339799240703])).drop 2).take 2).all (squareHeadFourthCheck 57541523965341613 40509232342592651263 (70243201813508792023,111400390403704158943,1994594657339799240703)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
