import Erdos1052Z11Weight4042Through4044ChecksKernel

namespace OMA.Erdos1052Z11Weight4042Through4044Checks

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (fermatRowGood2362)

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7000

private theorem fermat_1331 : fermatRowGood2362 (4042,1331,2) := by decide +kernel

theorem weight_4042_4044_fermat_rows_checked {w : ℕ} (hw : 4042 ≤ w ∧ w ≤ 4044) :
    (weight4042Through4044FermatRows w).all (fun row => decide (fermatRowGood2362 (w, row.1, row.2))) =
      true := by
  rcases weight_4042_through_4044_cases hw with rfl | rfl | rfl
  · change ([(1331,2)] : List (ℕ × ℕ)).all
      (fun row => decide (fermatRowGood2362 (4042, row.1, row.2))) = true
    simp only [List.all_cons, List.all_nil, decide_eq_true fermat_1331, Bool.and_true]
  · rfl
  · rfl

#print axioms weight_4042_4044_fermat_rows_checked

end OMA.Erdos1052Z11Weight4042Through4044Checks
