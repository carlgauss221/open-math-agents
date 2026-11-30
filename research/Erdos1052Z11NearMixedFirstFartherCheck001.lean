import Erdos1052Z11NearMixedFirstFartherCheck000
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

theorem modularFirstFartherHeads63Row11Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,487300670404803166207,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row12Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,487300670404803166207,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row13Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row14Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,487300670404803166207,842465452428012702013) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row15Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,487300670404803166207,935394667426513682431) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row16Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,487300670404803166207,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row17Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,498650091216252698623,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row18Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,498650091216252698623,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row19Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,498650091216252698623,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row20Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,498650091216252698623,921302829984080986111) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row21Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,498650091216252698623,935394667426513682431) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Row22Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,498650091216252698623,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads63Checked :
    squareFirstFartherHeads63.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads63, List.all_cons, List.all_nil, modularFirstFartherHeads63Row0Complete, modularFirstFartherHeads63Row1Complete, modularFirstFartherHeads63Row2Complete, modularFirstFartherHeads63Row3Complete, modularFirstFartherHeads63Row4Complete, modularFirstFartherHeads63Row5Complete, modularFirstFartherHeads63Row6Complete, modularFirstFartherHeads63Row7Complete, modularFirstFartherHeads63Row8Complete, modularFirstFartherHeads63Row9Complete, modularFirstFartherHeads63Row10Complete, modularFirstFartherHeads63Row11Complete, modularFirstFartherHeads63Row12Complete, modularFirstFartherHeads63Row13Complete, modularFirstFartherHeads63Row14Complete, modularFirstFartherHeads63Row15Complete, modularFirstFartherHeads63Row16Complete, modularFirstFartherHeads63Row17Complete, modularFirstFartherHeads63Row18Complete, modularFirstFartherHeads63Row19Complete, modularFirstFartherHeads63Row20Complete, modularFirstFartherHeads63Row21Complete, modularFirstFartherHeads63Row22Complete, Bool.and_self]

theorem modularFirstFartherHeads64Row0Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,527497616439822516223,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,527497616439822516223,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,527497616439822516223,842465452428012702013) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,527497616439822516223,921302829984080986111) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,527497616439822516223,935394667426513682431) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,527497616439822516223,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,574669824898593973831,842465452428012702013) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row8Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,574669824898593973831,921302829984080986111) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row9Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row10Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,648147725985517666303,842465452428012702013) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row11Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,648147725985517666303,921302829984080986111) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row12Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row13Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,648147725985517666303,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row14Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,842465452428012702013,921302829984080986111) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row15Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,842465452428012702013,935394667426513682431) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row16Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,842465452428012702013,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row17Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,921302829984080986111,935394667426513682431) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row18Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,921302829984080986111,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row19Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (70243201813508792023,935394667426513682431,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row20Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,104485412229994807747,487300670404803166207) = true := by
  decide +kernel

theorem modularFirstFartherHeads64Row21Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,104485412229994807747,498650091216252698623) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
