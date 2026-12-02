import Erdos1052Z11NineSophieSingleLeafCompositesKernel

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 11000

def nineSophieSingleLeafPrimesPage06 : List ℕ :=
  [4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787]

private theorem row4673 : nineSophieSingleLeafRowCheck 4673 = true := by
  decide +kernel

private theorem row4679 : nineSophieSingleLeafRowCheck 4679 = true := by
  decide +kernel

private theorem row4691 : nineSophieSingleLeafRowCheck 4691 = true := by
  decide +kernel

private theorem row4703 : nineSophieSingleLeafRowCheck 4703 = true := by
  decide +kernel

private theorem row4721 : nineSophieSingleLeafRowCheck 4721 = true := by
  decide +kernel

private theorem row4723 : nineSophieSingleLeafRowCheck 4723 = true := by
  decide +kernel

private theorem row4729 : nineSophieSingleLeafRowCheck 4729 = true := by
  decide +kernel

private theorem row4733 : nineSophieSingleLeafRowCheck 4733 = true := by
  decide +kernel

private theorem row4751 : nineSophieSingleLeafRowCheck 4751 = true := by
  decide +kernel

private theorem row4759 : nineSophieSingleLeafRowCheck 4759 = true := by
  decide +kernel

private theorem row4783 : nineSophieSingleLeafRowCheck 4783 = true := by
  decide +kernel

private theorem row4787 : nineSophieSingleLeafRowCheck 4787 = true := by
  decide +kernel

theorem nine_sophie_single_leaf_page_06_checked :
    nineSophieSingleLeafPrimesPage06.all nineSophieSingleLeafRowCheck = true := by
  simp only [nineSophieSingleLeafPrimesPage06, List.all_cons, List.all_nil,
    row4673, row4679, row4691, row4703, row4721, row4723, row4729, row4733, row4751,
    row4759, row4783, row4787, Bool.and_self]

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
