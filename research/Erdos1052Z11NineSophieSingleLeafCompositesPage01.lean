import Erdos1052Z11NineSophieSingleLeafCompositesKernel

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 11000

def nineSophieSingleLeafPrimesPage01 : List ℕ :=
  [4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253]

private theorem row4157 : nineSophieSingleLeafRowCheck 4157 = true := by
  decide +kernel

private theorem row4159 : nineSophieSingleLeafRowCheck 4159 = true := by
  decide +kernel

private theorem row4177 : nineSophieSingleLeafRowCheck 4177 = true := by
  decide +kernel

private theorem row4201 : nineSophieSingleLeafRowCheck 4201 = true := by
  decide +kernel

private theorem row4211 : nineSophieSingleLeafRowCheck 4211 = true := by
  decide +kernel

private theorem row4217 : nineSophieSingleLeafRowCheck 4217 = true := by
  decide +kernel

private theorem row4219 : nineSophieSingleLeafRowCheck 4219 = true := by
  decide +kernel

private theorem row4229 : nineSophieSingleLeafRowCheck 4229 = true := by
  decide +kernel

private theorem row4231 : nineSophieSingleLeafRowCheck 4231 = true := by
  decide +kernel

private theorem row4241 : nineSophieSingleLeafRowCheck 4241 = true := by
  decide +kernel

private theorem row4243 : nineSophieSingleLeafRowCheck 4243 = true := by
  decide +kernel

private theorem row4253 : nineSophieSingleLeafRowCheck 4253 = true := by
  decide +kernel

theorem nine_sophie_single_leaf_page_01_checked :
    nineSophieSingleLeafPrimesPage01.all nineSophieSingleLeafRowCheck = true := by
  simp only [nineSophieSingleLeafPrimesPage01, List.all_cons, List.all_nil,
    row4157, row4159, row4177, row4201, row4211, row4217, row4219, row4229, row4231,
    row4241, row4243, row4253, Bool.and_self]

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
