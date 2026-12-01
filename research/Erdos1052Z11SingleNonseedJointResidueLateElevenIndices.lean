import Erdos1052Z11SingleNonseedJointResidueFirstIndices

namespace OMA.Erdos1052Z11SingleNonseedJointResidueCases

open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (elevenSurvivors61390)

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private theorem eleven_window_piece_1 : elevenWindowCheck 1600 250 = true := by decide +kernel
private theorem eleven_window_piece_2 : elevenWindowCheck 1850 250 = true := by decide +kernel
private theorem eleven_window_piece_3 : elevenWindowCheck 2100 250 = true := by decide +kernel
private theorem eleven_window_piece_4 : elevenWindowCheck 2350 227 = true := by decide +kernel

private theorem eleven_window_checked : elevenWindowCheck 1447 1130 = true :=
  eleven_window_append (n := 153) (m := 977) eleven_window_first_nine
    (eleven_window_append (n := 250) (m := 727) eleven_window_piece_1
      (eleven_window_append (n := 250) (m := 477) eleven_window_piece_2
        (eleven_window_append (n := 250) (m := 227) eleven_window_piece_3 eleven_window_piece_4)))

theorem eleven_exponent_mem_late {e : ℕ}
    (heLo : 3200 ≤ e) (heHi : e < 5154) (he4 : e % 4 = 2)
    (ht : e / 2 ∈ elevenSurvivors61390) : e ∈ elevenExponents.drop 9 := by
  have hMem := eleven_exponent_mem_of_window_check eleven_window_checked (by decide)
    (by omega) heHi he4 ht
  have hChecked : (elevenExponents.all fun u =>
      decide (3200 ≤ u → u ∈ elevenExponents.drop 9)) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hChecked e hMem)) heLo

end OMA.Erdos1052Z11SingleNonseedJointResidueCases
