import Erdos1052Z11NineSophieSingleLeafCompositesKernel

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 11000

def nineSophieSingleLeafPrimesPage10 : List ℕ :=
  [5087, 5099, 5101, 5107, 5113, 5119]

private theorem row5087 : nineSophieSingleLeafRowCheck 5087 = true := by
  decide +kernel

private theorem row5099 : nineSophieSingleLeafRowCheck 5099 = true := by
  decide +kernel

private theorem row5101 : nineSophieSingleLeafRowCheck 5101 = true := by
  decide +kernel

private theorem row5107 : nineSophieSingleLeafRowCheck 5107 = true := by
  decide +kernel

private theorem row5113 : nineSophieSingleLeafRowCheck 5113 = true := by
  decide +kernel

private theorem row5119 : nineSophieSingleLeafRowCheck 5119 = true := by
  decide +kernel

theorem nine_sophie_single_leaf_page_10_checked :
    nineSophieSingleLeafPrimesPage10.all nineSophieSingleLeafRowCheck = true := by
  simp only [nineSophieSingleLeafPrimesPage10, List.all_cons, List.all_nil,
    row5087, row5099, row5101, row5107, row5113, row5119, Bool.and_self]

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
