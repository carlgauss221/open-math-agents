import Erdos1052Z11NineSophieSingleLeafCompositesKernel

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 11000

def nineSophieSingleLeafPrimesPage03 : List ℕ :=
  [4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463]

private theorem row4363 : nineSophieSingleLeafRowCheck 4363 = true := by
  decide +kernel

private theorem row4373 : nineSophieSingleLeafRowCheck 4373 = true := by
  decide +kernel

private theorem row4391 : nineSophieSingleLeafRowCheck 4391 = true := by
  decide +kernel

private theorem row4397 : nineSophieSingleLeafRowCheck 4397 = true := by
  decide +kernel

private theorem row4409 : nineSophieSingleLeafRowCheck 4409 = true := by
  decide +kernel

private theorem row4421 : nineSophieSingleLeafRowCheck 4421 = true := by
  decide +kernel

private theorem row4423 : nineSophieSingleLeafRowCheck 4423 = true := by
  decide +kernel

private theorem row4441 : nineSophieSingleLeafRowCheck 4441 = true := by
  decide +kernel

private theorem row4447 : nineSophieSingleLeafRowCheck 4447 = true := by
  decide +kernel

private theorem row4451 : nineSophieSingleLeafRowCheck 4451 = true := by
  decide +kernel

private theorem row4457 : nineSophieSingleLeafRowCheck 4457 = true := by
  decide +kernel

private theorem row4463 : nineSophieSingleLeafRowCheck 4463 = true := by
  decide +kernel

theorem nine_sophie_single_leaf_page_03_checked :
    nineSophieSingleLeafPrimesPage03.all nineSophieSingleLeafRowCheck = true := by
  simp only [nineSophieSingleLeafPrimesPage03, List.all_cons, List.all_nil,
    row4363, row4373, row4391, row4397, row4409, row4421, row4423, row4441, row4447,
    row4451, row4457, row4463, Bool.and_self]

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
