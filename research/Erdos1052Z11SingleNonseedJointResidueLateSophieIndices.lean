import Erdos1052Z11SingleNonseedJointResidueFirstIndices
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleNonseedJointResidueCases

open private sophie_window_first_1 from Erdos1052Z11SingleNonseedJointResidueFirstIndices

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private theorem sophie_window_piece_2 : sophieWindowCheck 3466 500 = true := by decide +kernel
private theorem sophie_window_piece_3 : sophieWindowCheck 3966 500 = true := by decide +kernel
private theorem sophie_window_piece_4 : sophieWindowCheck 4466 500 = true := by decide +kernel
private theorem sophie_window_piece_5 : sophieWindowCheck 4966 160 = true := by decide +kernel

private theorem sophie_window_checked : sophieWindowCheck 2503 2623 = true :=
  sophie_window_append (n := 500) (m := 2123) sophie_window_first_0
    (sophie_window_append (n := 463) (m := 1660) sophie_window_first_1
      (sophie_window_append (n := 500) (m := 1160) sophie_window_piece_2
        (sophie_window_append (n := 500) (m := 660) sophie_window_piece_3
          (sophie_window_append (n := 500) (m := 160) sophie_window_piece_4 sophie_window_piece_5))))

theorem sophie_index_mem_late {s : ℕ}
    (hsPrime : s.Prime) (hsLo : 3466 ≤ s) (hsHi : s ≤ 5125) (hsMod : s % 8 = 1 ∨ s % 8 = 3) :
    s ∈ sophieBinaryIndices.drop 63 := by
  have hMem := sophie_index_mem_of_window_check sophie_window_checked hsPrime
    (by omega) (by omega) (by omega) hsMod
  have hChecked : (sophieBinaryIndices.all fun u =>
      decide (3466 ≤ u → u ∈ sophieBinaryIndices.drop 63)) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hChecked s hMem)) hsLo

end OMA.Erdos1052Z11SingleNonseedJointResidueCases
