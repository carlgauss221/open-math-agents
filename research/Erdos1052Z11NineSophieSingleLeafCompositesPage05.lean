import Erdos1052Z11NineSophieSingleLeafCompositesKernel

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 11000

def nineSophieSingleLeafPrimesPage05 : List ℕ :=
  [4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663]

private theorem row4583 : nineSophieSingleLeafRowCheck 4583 = true := by
  decide +kernel

private theorem row4591 : nineSophieSingleLeafRowCheck 4591 = true := by
  decide +kernel

private theorem row4597 : nineSophieSingleLeafRowCheck 4597 = true := by
  decide +kernel

private theorem row4603 : nineSophieSingleLeafRowCheck 4603 = true := by
  decide +kernel

private theorem row4621 : nineSophieSingleLeafRowCheck 4621 = true := by
  decide +kernel

private theorem row4637 : nineSophieSingleLeafRowCheck 4637 = true := by
  decide +kernel

private theorem row4639 : nineSophieSingleLeafRowCheck 4639 = true := by
  decide +kernel

private theorem row4643 : nineSophieSingleLeafRowCheck 4643 = true := by
  decide +kernel

private theorem row4649 : nineSophieSingleLeafRowCheck 4649 = true := by
  decide +kernel

private theorem row4651 : nineSophieSingleLeafRowCheck 4651 = true := by
  decide +kernel

private theorem row4657 : nineSophieSingleLeafRowCheck 4657 = true := by
  decide +kernel

private theorem row4663 : nineSophieSingleLeafRowCheck 4663 = true := by
  decide +kernel

theorem nine_sophie_single_leaf_page_05_checked :
    nineSophieSingleLeafPrimesPage05.all nineSophieSingleLeafRowCheck = true := by
  simp only [nineSophieSingleLeafPrimesPage05, List.all_cons, List.all_nil,
    row4583, row4591, row4597, row4603, row4621, row4637, row4639, row4643, row4649,
    row4651, row4657, row4663, Bool.and_self]

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
