import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0039
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0040

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00015_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 = [383634630657928331263, 487300670404803166207, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1534538522631621049663] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00211_457,
      near_prefix_3_numeric_00212_457,
      near_prefix_3_numeric_00213_457,
      near_prefix_3_numeric_00214_457,
      near_prefix_3_numeric_00215_457,
      near_prefix_3_numeric_00216_457,
      near_prefix_3_numeric_00217_457,
      near_prefix_3_numeric_00218_457,
      near_prefix_3_numeric_00219_457,
      near_prefix_3_numeric_00220_457,
      near_prefix_3_numeric_00221_457, trivial⟩

#print axioms near_prefix_3_join_00015_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
