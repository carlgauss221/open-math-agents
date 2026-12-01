import Erdos1052Z11Weight4040And4041ChecksKernel

namespace OMA.Erdos1052Z11Weight4040And4041Checks

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (fermatRowGood2362)

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7000

private theorem fermat_301817304437 : fermatRowGood2362 (4040,301817304437,2) := by decide +kernel
private theorem fermat_2858292556493 : fermatRowGood2362 (4040,2858292556493,2) := by decide +kernel

theorem weight_4040_fermat_part0_checked : (weight4040And4041FermatRows 4040 |>.take 2).all
    (fun row => decide (fermatRowGood2362 (4040, row.1, row.2))) = true := by
  change ([(301817304437,2),(2858292556493,2)] : List (ℕ × ℕ)).all
    (fun row => decide (fermatRowGood2362 (4040, row.1, row.2))) = true
  simp only [List.all_cons, List.all_nil,
      decide_eq_true fermat_301817304437,
      decide_eq_true fermat_2858292556493, Bool.and_true]

#print axioms weight_4040_fermat_part0_checked

end OMA.Erdos1052Z11Weight4040And4041Checks
