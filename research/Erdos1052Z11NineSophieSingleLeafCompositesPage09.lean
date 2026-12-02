import Erdos1052Z11NineSophieSingleLeafCompositesKernel

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 11000

def nineSophieSingleLeafPrimesPage09 : List ℕ :=
  [4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081]

private theorem row4993 : nineSophieSingleLeafRowCheck 4993 = true := by
  decide +kernel

private theorem row4999 : nineSophieSingleLeafRowCheck 4999 = true := by
  decide +kernel

private theorem row5003 : nineSophieSingleLeafRowCheck 5003 = true := by
  decide +kernel

private theorem row5009 : nineSophieSingleLeafRowCheck 5009 = true := by
  decide +kernel

private theorem row5011 : nineSophieSingleLeafRowCheck 5011 = true := by
  decide +kernel

private theorem row5021 : nineSophieSingleLeafRowCheck 5021 = true := by
  decide +kernel

private theorem row5023 : nineSophieSingleLeafRowCheck 5023 = true := by
  decide +kernel

private theorem row5039 : nineSophieSingleLeafRowCheck 5039 = true := by
  decide +kernel

private theorem row5051 : nineSophieSingleLeafRowCheck 5051 = true := by
  decide +kernel

private theorem row5059 : nineSophieSingleLeafRowCheck 5059 = true := by
  decide +kernel

private theorem row5077 : nineSophieSingleLeafRowCheck 5077 = true := by
  decide +kernel

private theorem row5081 : nineSophieSingleLeafRowCheck 5081 = true := by
  decide +kernel

theorem nine_sophie_single_leaf_page_09_checked :
    nineSophieSingleLeafPrimesPage09.all nineSophieSingleLeafRowCheck = true := by
  simp only [nineSophieSingleLeafPrimesPage09, List.all_cons, List.all_nil,
    row4993, row4999, row5003, row5009, row5011, row5021, row5023, row5039, row5051,
    row5059, row5077, row5081, Bool.and_self]

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
