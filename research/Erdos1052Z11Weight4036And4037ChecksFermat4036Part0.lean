import Erdos1052Z11Weight4036And4037ChecksKernel

namespace OMA.Erdos1052Z11Weight4036And4037Checks

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (fermatRowGood2362)

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7000

private theorem fermat_1815336459893 : fermatRowGood2362 (4036,1815336459893,2) := by decide +kernel
private theorem fermat_2858300734157 : fermatRowGood2362 (4036,2858300734157,2) := by decide +kernel

theorem weight_4036_fermat_part0_checked : (weight4036And4037FermatRows 4036 |>.take 2).all
    (fun row => decide (fermatRowGood2362 (4036, row.1, row.2))) = true := by
  change ([(1815336459893,2),(2858300734157,2)] : List (ℕ × ℕ)).all
    (fun row => decide (fermatRowGood2362 (4036, row.1, row.2))) = true
  simp only [List.all_cons, List.all_nil,
      decide_eq_true fermat_1815336459893,
      decide_eq_true fermat_2858300734157, Bool.and_true]

#print axioms weight_4036_fermat_part0_checked

end OMA.Erdos1052Z11Weight4036And4037Checks
