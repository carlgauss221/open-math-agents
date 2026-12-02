import Erdos1052Z11NineSophieSingleLeafCompositesKernel

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 11000

def nineSophieSingleLeafPrimesPage07 : List ℕ :=
  [4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903]

private theorem row4789 : nineSophieSingleLeafRowCheck 4789 = true := by
  decide +kernel

private theorem row4793 : nineSophieSingleLeafRowCheck 4793 = true := by
  decide +kernel

private theorem row4799 : nineSophieSingleLeafRowCheck 4799 = true := by
  decide +kernel

private theorem row4801 : nineSophieSingleLeafRowCheck 4801 = true := by
  decide +kernel

private theorem row4813 : nineSophieSingleLeafRowCheck 4813 = true := by
  decide +kernel

private theorem row4817 : nineSophieSingleLeafRowCheck 4817 = true := by
  decide +kernel

private theorem row4831 : nineSophieSingleLeafRowCheck 4831 = true := by
  decide +kernel

private theorem row4861 : nineSophieSingleLeafRowCheck 4861 = true := by
  decide +kernel

private theorem row4871 : nineSophieSingleLeafRowCheck 4871 = true := by
  decide +kernel

private theorem row4877 : nineSophieSingleLeafRowCheck 4877 = true := by
  decide +kernel

private theorem row4889 : nineSophieSingleLeafRowCheck 4889 = true := by
  decide +kernel

private theorem row4903 : nineSophieSingleLeafRowCheck 4903 = true := by
  decide +kernel

theorem nine_sophie_single_leaf_page_07_checked :
    nineSophieSingleLeafPrimesPage07.all nineSophieSingleLeafRowCheck = true := by
  simp only [nineSophieSingleLeafPrimesPage07, List.all_cons, List.all_nil,
    row4789, row4793, row4799, row4801, row4813, row4817, row4831, row4861, row4871,
    row4877, row4889, row4903, Bool.and_self]

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
