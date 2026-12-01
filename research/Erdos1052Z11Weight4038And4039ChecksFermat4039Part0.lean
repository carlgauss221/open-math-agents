import Erdos1052Z11Weight4038And4039ChecksKernel

namespace OMA.Erdos1052Z11Weight4038And4039Checks

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (fermatRowGood2362)

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7000

private theorem fermat_1771561 : fermatRowGood2362 (4039,1771561,2) := by decide +kernel
private theorem fermat_2147477503 : fermatRowGood2362 (4039,2147477503,2) := by decide +kernel

theorem weight_4039_fermat_part0_checked : (weight4038And4039FermatRows 4039 |>.take 2).all
    (fun row => decide (fermatRowGood2362 (4039, row.1, row.2))) = true := by
  change ([(1771561,2),(2147477503,2)] : List (ℕ × ℕ)).all
    (fun row => decide (fermatRowGood2362 (4039, row.1, row.2))) = true
  simp only [List.all_cons, List.all_nil,
      decide_eq_true fermat_1771561,
      decide_eq_true fermat_2147477503, Bool.and_true]

#print axioms weight_4039_fermat_part0_checked

end OMA.Erdos1052Z11Weight4038And4039Checks
