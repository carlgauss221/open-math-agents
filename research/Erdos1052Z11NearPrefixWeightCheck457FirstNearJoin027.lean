import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin026
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0376
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0377
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0378
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0379
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0380
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0381
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0382
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0383
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0384
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0385
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0386
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0387
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0388
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0389

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00135_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 487300670404803166207 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 487300670404803166207 = [498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00134_457,
      near_prefix_0_numeric_02221_457,
      near_prefix_0_numeric_02222_457,
      near_prefix_0_numeric_02223_457,
      near_prefix_0_numeric_02224_457,
      near_prefix_0_numeric_02225_457,
      near_prefix_0_numeric_02226_457,
      near_prefix_0_numeric_02227_457,
      near_prefix_0_numeric_02228_457,
      near_prefix_0_numeric_02229_457, trivial⟩

theorem near_prefix_0_join_00136_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 498650091216252698623 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 498650091216252698623 = [527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02230_457,
      near_prefix_0_numeric_02231_457,
      near_prefix_0_numeric_02232_457,
      near_prefix_0_numeric_02233_457,
      near_prefix_0_numeric_02234_457,
      near_prefix_0_numeric_02235_457,
      near_prefix_0_numeric_02236_457,
      near_prefix_0_numeric_02237_457,
      near_prefix_0_numeric_02238_457,
      near_prefix_0_numeric_02239_457, trivial⟩

theorem near_prefix_0_join_00137_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 527497616439822516223 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02240_457,
      near_prefix_0_numeric_02241_457,
      near_prefix_0_numeric_02242_457,
      near_prefix_0_numeric_02243_457,
      near_prefix_0_numeric_02244_457,
      near_prefix_0_numeric_02245_457,
      near_prefix_0_numeric_02246_457,
      near_prefix_0_numeric_02247_457,
      near_prefix_0_numeric_02248_457, trivial⟩

theorem near_prefix_0_join_00138_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 574669824898593973831 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 574669824898593973831 = [648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02249_457,
      near_prefix_0_numeric_02250_457,
      near_prefix_0_numeric_02251_457,
      near_prefix_0_numeric_02252_457,
      near_prefix_0_numeric_02253_457,
      near_prefix_0_numeric_02254_457,
      near_prefix_0_numeric_02255_457,
      near_prefix_0_numeric_02256_457,
      near_prefix_0_numeric_02257_457, trivial⟩

theorem near_prefix_0_join_00139_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 648147725985517666303 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 648147725985517666303 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_02258_457,
      near_prefix_0_numeric_02259_457,
      near_prefix_0_numeric_02260_457,
      near_prefix_0_numeric_02261_457,
      near_prefix_0_numeric_02262_457,
      near_prefix_0_numeric_02263_457, trivial⟩

#print axioms near_prefix_0_join_00139_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
