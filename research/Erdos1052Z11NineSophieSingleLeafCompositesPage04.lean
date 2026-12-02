import Erdos1052Z11NineSophieSingleLeafCompositesKernel

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 11000

def nineSophieSingleLeafPrimesPage04 : List ℕ :=
  [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567]

private theorem row4481 : nineSophieSingleLeafRowCheck 4481 = true := by
  decide +kernel

private theorem row4483 : nineSophieSingleLeafRowCheck 4483 = true := by
  decide +kernel

private theorem row4493 : nineSophieSingleLeafRowCheck 4493 = true := by
  decide +kernel

private theorem row4507 : nineSophieSingleLeafRowCheck 4507 = true := by
  decide +kernel

private theorem row4513 : nineSophieSingleLeafRowCheck 4513 = true := by
  decide +kernel

private theorem row4517 : nineSophieSingleLeafRowCheck 4517 = true := by
  decide +kernel

private theorem row4519 : nineSophieSingleLeafRowCheck 4519 = true := by
  decide +kernel

private theorem row4523 : nineSophieSingleLeafRowCheck 4523 = true := by
  decide +kernel

private theorem row4547 : nineSophieSingleLeafRowCheck 4547 = true := by
  decide +kernel

private theorem row4549 : nineSophieSingleLeafRowCheck 4549 = true := by
  decide +kernel

private theorem row4561 : nineSophieSingleLeafRowCheck 4561 = true := by
  decide +kernel

private theorem row4567 : nineSophieSingleLeafRowCheck 4567 = true := by
  decide +kernel

theorem nine_sophie_single_leaf_page_04_checked :
    nineSophieSingleLeafPrimesPage04.all nineSophieSingleLeafRowCheck = true := by
  simp only [nineSophieSingleLeafPrimesPage04, List.all_cons, List.all_nil,
    row4481, row4483, row4493, row4507, row4513, row4517, row4519, row4523, row4547,
    row4549, row4561, row4567, Bool.and_self]

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
