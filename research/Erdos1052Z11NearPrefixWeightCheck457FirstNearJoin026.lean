import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0363
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0364
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0365
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0366
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0367
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0368
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0369
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0370
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0371
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0372
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0373
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0374
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0375

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00130_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02161_457,
      near_prefix_0_numeric_02162_457,
      near_prefix_0_numeric_02163_457,
      near_prefix_0_numeric_02164_457,
      near_prefix_0_numeric_02165_457,
      near_prefix_0_numeric_02166_457,
      near_prefix_0_numeric_02167_457,
      near_prefix_0_numeric_02168_457,
      near_prefix_0_numeric_02169_457,
      near_prefix_0_numeric_02170_457,
      near_prefix_0_numeric_02171_457,
      near_prefix_0_numeric_02172_457,
      near_prefix_0_numeric_02173_457, trivial⟩

theorem near_prefix_0_join_00131_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02174_457,
      near_prefix_0_numeric_02175_457,
      near_prefix_0_numeric_02176_457,
      near_prefix_0_numeric_02177_457,
      near_prefix_0_numeric_02178_457,
      near_prefix_0_numeric_02179_457,
      near_prefix_0_numeric_02180_457,
      near_prefix_0_numeric_02181_457,
      near_prefix_0_numeric_02182_457,
      near_prefix_0_numeric_02183_457,
      near_prefix_0_numeric_02184_457,
      near_prefix_0_numeric_02185_457,
      near_prefix_0_numeric_02186_457, trivial⟩

theorem near_prefix_0_join_00132_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 421232720687428272127 527497616439822516223 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 421232720687428272127 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02187_457,
      near_prefix_0_numeric_02188_457,
      near_prefix_0_numeric_02189_457,
      near_prefix_0_numeric_02190_457,
      near_prefix_0_numeric_02191_457,
      near_prefix_0_numeric_02192_457,
      near_prefix_0_numeric_02193_457,
      near_prefix_0_numeric_02194_457,
      near_prefix_0_numeric_02195_457,
      near_prefix_0_numeric_02196_457,
      near_prefix_0_numeric_02197_457,
      near_prefix_0_numeric_02198_457, trivial⟩

theorem near_prefix_0_join_00133_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 421232720687428272127 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 421232720687428272127 = [487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00130_457,
      near_prefix_0_join_00131_457,
      near_prefix_0_join_00132_457,
      near_prefix_0_numeric_02199_457,
      near_prefix_0_numeric_02200_457,
      near_prefix_0_numeric_02201_457,
      near_prefix_0_numeric_02202_457,
      near_prefix_0_numeric_02203_457,
      near_prefix_0_numeric_02204_457,
      near_prefix_0_numeric_02205_457,
      near_prefix_0_numeric_02206_457,
      near_prefix_0_numeric_02207_457,
      near_prefix_0_numeric_02208_457,
      near_prefix_0_numeric_02209_457, trivial⟩

theorem near_prefix_0_join_00134_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02210_457,
      near_prefix_0_numeric_02211_457,
      near_prefix_0_numeric_02212_457,
      near_prefix_0_numeric_02213_457,
      near_prefix_0_numeric_02214_457,
      near_prefix_0_numeric_02215_457,
      near_prefix_0_numeric_02216_457,
      near_prefix_0_numeric_02217_457,
      near_prefix_0_numeric_02218_457,
      near_prefix_0_numeric_02219_457,
      near_prefix_0_numeric_02220_457, trivial⟩

#print axioms near_prefix_0_join_00134_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
