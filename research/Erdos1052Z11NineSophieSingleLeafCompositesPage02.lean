import Erdos1052Z11NineSophieSingleLeafCompositesKernel

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 11000

def nineSophieSingleLeafPrimesPage02 : List ℕ :=
  [4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357]

private theorem row4259 : nineSophieSingleLeafRowCheck 4259 = true := by
  decide +kernel

private theorem row4261 : nineSophieSingleLeafRowCheck 4261 = true := by
  decide +kernel

private theorem row4271 : nineSophieSingleLeafRowCheck 4271 = true := by
  decide +kernel

private theorem row4273 : nineSophieSingleLeafRowCheck 4273 = true := by
  decide +kernel

private theorem row4283 : nineSophieSingleLeafRowCheck 4283 = true := by
  decide +kernel

private theorem row4289 : nineSophieSingleLeafRowCheck 4289 = true := by
  decide +kernel

private theorem row4297 : nineSophieSingleLeafRowCheck 4297 = true := by
  decide +kernel

private theorem row4327 : nineSophieSingleLeafRowCheck 4327 = true := by
  decide +kernel

private theorem row4337 : nineSophieSingleLeafRowCheck 4337 = true := by
  decide +kernel

private theorem row4339 : nineSophieSingleLeafRowCheck 4339 = true := by
  decide +kernel

private theorem row4349 : nineSophieSingleLeafRowCheck 4349 = true := by
  decide +kernel

private theorem row4357 : nineSophieSingleLeafRowCheck 4357 = true := by
  decide +kernel

theorem nine_sophie_single_leaf_page_02_checked :
    nineSophieSingleLeafPrimesPage02.all nineSophieSingleLeafRowCheck = true := by
  simp only [nineSophieSingleLeafPrimesPage02, List.all_cons, List.all_nil,
    row4259, row4261, row4271, row4273, row4283, row4289, row4297, row4327, row4337,
    row4339, row4349, row4357, Bool.and_self]

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
