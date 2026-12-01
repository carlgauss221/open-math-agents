import Erdos1052Z11Weight4040And4041ChecksKernel

namespace OMA.Erdos1052Z11Weight4040And4041Checks

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (fermatRowGood2362)

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7000

private theorem fermat_316783334527 : fermatRowGood2362 (4041,316783334527,2) := by decide +kernel
private theorem fermat_414998788171 : fermatRowGood2362 (4041,414998788171,2) := by decide +kernel
private theorem fermat_1965081755527 : fermatRowGood2362 (4041,1965081755527,2) := by decide +kernel

theorem weight_4041_fermat_part1_checked : (weight4040And4041FermatRows 4041 |>.drop 2).all
    (fun row => decide (fermatRowGood2362 (4041, row.1, row.2))) = true := by
  change ([(316783334527,2),(414998788171,2),(1965081755527,2)] : List (ℕ × ℕ)).all
    (fun row => decide (fermatRowGood2362 (4041, row.1, row.2))) = true
  simp only [List.all_cons, List.all_nil,
      decide_eq_true fermat_316783334527,
      decide_eq_true fermat_414998788171,
      decide_eq_true fermat_1965081755527, Bool.and_true]

#print axioms weight_4041_fermat_part1_checked

end OMA.Erdos1052Z11Weight4040And4041Checks
