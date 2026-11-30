import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem squareFirstNearHeads204Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,648147725985517666303,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads204Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,648147725985517666303,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads204Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,648147725985517666303,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads204Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,648147725985517666303,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads204Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,648147725985517666303,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads204Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,648147725985517666303,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads204Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,648147725985517666303,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads204Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,648147725985517666303,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads204Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,648147725985517666303,2190080839788595206463) = true := by
  decide +kernel

theorem squareFirstNearHeads204Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,648147725985517666303,2450808588881491496767) = true := by
  decide +kernel

theorem squareFirstNearHeads204Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,842465452428012702013,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads204Checked :
    squareFirstNearHeads204.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads204, List.all_cons, List.all_nil, squareFirstNearHeads204Row0Complete, squareFirstNearHeads204Row1Complete, squareFirstNearHeads204Row2Complete, squareFirstNearHeads204Row3Complete, squareFirstNearHeads204Row4Complete, squareFirstNearHeads204Row5Complete, squareFirstNearHeads204Row6Complete, squareFirstNearHeads204Row7Complete, squareFirstNearHeads204Row8Complete, squareFirstNearHeads204Row9Complete, squareFirstNearHeads204Row10Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
