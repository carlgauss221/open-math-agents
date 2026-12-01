import Erdos1052Z11Weight4048And4049ChecksKernel

namespace OMA.Erdos1052Z11Weight4048And4049Checks

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (fermatRowGood2362)

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7000

private theorem fermat_1 : fermatRowGood2362 (4049,1,3) := by decide +kernel
private theorem fermat_1771561 : fermatRowGood2362 (4049,1771561,2) := by decide +kernel
private theorem fermat_907039141 : fermatRowGood2362 (4049,907039141,2) := by decide +kernel
private theorem fermat_3429742051 : fermatRowGood2362 (4049,3429742051,2) := by decide +kernel

theorem weight_4048_4049_fermat_rows_checked {w : ℕ} (hw : w = 4048 ∨ w = 4049) :
    (weight4048And4049FermatRows w).all (fun row => decide (fermatRowGood2362 (w, row.1, row.2))) =
      true := by
  rcases hw with rfl | rfl
  · rfl
  · change ([(1,3),(1771561,2),(907039141,2),(3429742051,2)] : List (ℕ × ℕ)).all
      (fun row => decide (fermatRowGood2362 (4049, row.1, row.2))) = true
    simp only [List.all_cons, List.all_nil, decide_eq_true fermat_1,
      decide_eq_true fermat_1771561, decide_eq_true fermat_907039141,
      decide_eq_true fermat_3429742051, Bool.and_true]

#print axioms weight_4048_4049_fermat_rows_checked

end OMA.Erdos1052Z11Weight4048And4049Checks
