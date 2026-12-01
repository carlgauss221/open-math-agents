import Erdos1052Z11Weight4038And4039ChecksKernel

namespace OMA.Erdos1052Z11Weight4038And4039Checks

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (fermatRowGood2362)

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7000

private theorem fermat_178643795957 : fermatRowGood2362 (4038,178643795957,2) := by decide +kernel
private theorem fermat_2858292556493 : fermatRowGood2362 (4038,2858292556493,2) := by decide +kernel

theorem weight_4038_fermat_part1_checked : (weight4038And4039FermatRows 4038 |>.drop 2).all
    (fun row => decide (fermatRowGood2362 (4038, row.1, row.2))) = true := by
  change ([(178643795957,2),(2858292556493,2)] : List (ℕ × ℕ)).all
    (fun row => decide (fermatRowGood2362 (4038, row.1, row.2))) = true
  simp only [List.all_cons, List.all_nil,
      decide_eq_true fermat_178643795957,
      decide_eq_true fermat_2858292556493, Bool.and_true]

#print axioms weight_4038_fermat_part1_checked

end OMA.Erdos1052Z11Weight4038And4039Checks
