import Erdos1052Z11NearSquareFirstFartherCheck028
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

theorem squareFirstFartherHeads27Row1Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,104485412229994807747,8439961874473915773151) = true := by
  decide +kernel

theorem squareFirstFartherHeads27Row2Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,104485412229994807747,9803234355525965987071) = true := by
  decide +kernel

theorem squareFirstFartherHeads27Row3Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,104485412229994807747,9803234355530954362111) = true := by
  decide +kernel

theorem squareFirstFartherHeads27Row4Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,104485412229994807747,10953302443211727306751) = true := by
  decide +kernel

theorem squareFirstFartherHeads27Row5Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,104485412229994807747,17856397159012483403551) = true := by
  decide +kernel

theorem squareFirstFartherHeads27Row6Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,104485412229994807747,18505519322966204489971) = true := by
  decide +kernel

theorem squareFirstFartherHeads27Row7Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,104485412229994807747,19606468684492554823507) = true := by
  decide +kernel

theorem squareFirstFartherHeads27Checked :
    squareFirstFartherHeads27.all (squareHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads27, List.all_cons, List.all_nil, squareFirstFartherHeads27Row0Complete, squareFirstFartherHeads27Row1Complete, squareFirstFartherHeads27Row2Complete, squareFirstFartherHeads27Row3Complete, squareFirstFartherHeads27Row4Complete, squareFirstFartherHeads27Row5Complete, squareFirstFartherHeads27Row6Complete, squareFirstFartherHeads27Row7Complete, Bool.and_self]

theorem squareFirstFartherHeads28Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 (nearPrefixProducts 57541523965341613 40509232342592651263 [70243201813508792023,111400390403704158943,1197513616878056488663])).drop 0).take 2).all (squareHeadFourthCheck 57541523965341613 40509232342592651263 (70243201813508792023,111400390403704158943,1197513616878056488663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
