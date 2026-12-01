import Erdos1052Z11Weight4038And4039ChecksKernel

namespace OMA.Erdos1052Z11Weight4038And4039Checks

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (fermatRowGood2362)

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7000

private theorem fermat_3429742051 : fermatRowGood2362 (4039,3429742051,2) := by decide +kernel
private theorem fermat_3138428376721 : fermatRowGood2362 (4039,3138428376721,2) := by decide +kernel

theorem weight_4039_fermat_part1_checked : (weight4038And4039FermatRows 4039 |>.drop 2).all
    (fun row => decide (fermatRowGood2362 (4039, row.1, row.2))) = true := by
  change ([(3429742051,2),(3138428376721,2)] : List (ℕ × ℕ)).all
    (fun row => decide (fermatRowGood2362 (4039, row.1, row.2))) = true
  simp only [List.all_cons, List.all_nil,
      decide_eq_true fermat_3429742051,
      decide_eq_true fermat_3138428376721, Bool.and_true]

#print axioms weight_4039_fermat_part1_checked

end OMA.Erdos1052Z11Weight4038And4039Checks
