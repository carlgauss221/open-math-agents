import Erdos1052Z11Weight4040And4041ChecksKernel

namespace OMA.Erdos1052Z11Weight4040And4041Checks

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (fermatRowGood2362)

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7000

private theorem fermat_121 : fermatRowGood2362 (4041,121,2) := by decide +kernel
private theorem fermat_27437936767 : fermatRowGood2362 (4041,27437936767,2) := by decide +kernel

theorem weight_4041_fermat_part0_checked : (weight4040And4041FermatRows 4041 |>.take 2).all
    (fun row => decide (fermatRowGood2362 (4041, row.1, row.2))) = true := by
  change ([(121,2),(27437936767,2)] : List (ℕ × ℕ)).all
    (fun row => decide (fermatRowGood2362 (4041, row.1, row.2))) = true
  simp only [List.all_cons, List.all_nil,
      decide_eq_true fermat_121,
      decide_eq_true fermat_27437936767, Bool.and_true]

#print axioms weight_4041_fermat_part0_checked

end OMA.Erdos1052Z11Weight4040And4041Checks
