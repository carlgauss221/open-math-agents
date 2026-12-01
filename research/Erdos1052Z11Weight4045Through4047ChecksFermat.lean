import Erdos1052Z11Weight4045Through4047ChecksKernel

namespace OMA.Erdos1052Z11Weight4045Through4047Checks

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (fermatRowGood2362)

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7000

private theorem fermat_1331 : fermatRowGood2362 (4046,1331,2) := by decide +kernel
private theorem fermat_23622320117 : fermatRowGood2362 (4046,23622320117,2) := by decide +kernel
private theorem fermat_28798484957 : fermatRowGood2362 (4046,28798484957,2) := by decide +kernel
private theorem fermat_214358881 : fermatRowGood2362 (4047,214358881,2) := by decide +kernel

theorem weight_4045_4047_fermat_rows_checked {w : ℕ} (hw : 4045 ≤ w ∧ w ≤ 4047) :
    (weight4045Through4047FermatRows w).all (fun row => decide (fermatRowGood2362 (w, row.1, row.2))) =
      true := by
  rcases weight_4045_through_4047_cases hw with rfl | rfl | rfl
  · rfl
  · change ([(1331,2),(23622320117,2),(28798484957,2)] : List (ℕ × ℕ)).all
      (fun row => decide (fermatRowGood2362 (4046, row.1, row.2))) = true
    simp only [List.all_cons, List.all_nil, decide_eq_true fermat_1331,
      decide_eq_true fermat_23622320117, decide_eq_true fermat_28798484957, Bool.and_true]
  · change ([(214358881,2)] : List (ℕ × ℕ)).all
      (fun row => decide (fermatRowGood2362 (4047, row.1, row.2))) = true
    simp only [List.all_cons, List.all_nil, decide_eq_true fermat_214358881, Bool.and_true]

#print axioms weight_4045_4047_fermat_rows_checked

end OMA.Erdos1052Z11Weight4045Through4047Checks
