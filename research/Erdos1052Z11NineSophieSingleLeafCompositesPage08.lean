import Erdos1052Z11NineSophieSingleLeafCompositesKernel

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 11000

def nineSophieSingleLeafPrimesPage08 : List ℕ :=
  [4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987]

private theorem row4909 : nineSophieSingleLeafRowCheck 4909 = true := by
  decide +kernel

private theorem row4919 : nineSophieSingleLeafRowCheck 4919 = true := by
  decide +kernel

private theorem row4931 : nineSophieSingleLeafRowCheck 4931 = true := by
  decide +kernel

private theorem row4933 : nineSophieSingleLeafRowCheck 4933 = true := by
  decide +kernel

private theorem row4937 : nineSophieSingleLeafRowCheck 4937 = true := by
  decide +kernel

private theorem row4943 : nineSophieSingleLeafRowCheck 4943 = true := by
  decide +kernel

private theorem row4951 : nineSophieSingleLeafRowCheck 4951 = true := by
  decide +kernel

private theorem row4957 : nineSophieSingleLeafRowCheck 4957 = true := by
  decide +kernel

private theorem row4967 : nineSophieSingleLeafRowCheck 4967 = true := by
  decide +kernel

private theorem row4969 : nineSophieSingleLeafRowCheck 4969 = true := by
  decide +kernel

private theorem row4973 : nineSophieSingleLeafRowCheck 4973 = true := by
  decide +kernel

private theorem row4987 : nineSophieSingleLeafRowCheck 4987 = true := by
  decide +kernel

theorem nine_sophie_single_leaf_page_08_checked :
    nineSophieSingleLeafPrimesPage08.all nineSophieSingleLeafRowCheck = true := by
  simp only [nineSophieSingleLeafPrimesPage08, List.all_cons, List.all_nil,
    row4909, row4919, row4931, row4933, row4937, row4943, row4951, row4957, row4967,
    row4969, row4973, row4987, Bool.and_self]

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
