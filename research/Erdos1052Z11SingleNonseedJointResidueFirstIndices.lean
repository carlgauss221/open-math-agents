import Erdos1052Z11SingleNonseedJointResidueCoverage

namespace OMA.Erdos1052Z11SingleNonseedJointResidueCases

open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (elevenSurvivors61390)

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

theorem eleven_window_first_nine : elevenWindowCheck 1447 153 = true := by decide +kernel

theorem eleven_exponent_mem_first_nine {e : ℕ}
    (heLo : 2894 ≤ e) (heHi : e < 3200) (he4 : e % 4 = 2)
    (ht : e / 2 ∈ elevenSurvivors61390) : e ∈ elevenExponents.take 9 := by
  have hMem := eleven_exponent_mem_of_window_check eleven_window_first_nine (by decide)
    heLo heHi he4 ht
  have hChecked : (elevenExponents.all fun u =>
      decide (u < 3200 → u ∈ elevenExponents.take 9)) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hChecked e hMem)) heHi

theorem sophie_window_first_0 : sophieWindowCheck 2503 500 = true := by decide +kernel
private theorem sophie_window_first_1 : sophieWindowCheck 3003 463 = true := by decide +kernel

theorem sophie_index_mem_first_range {s : ℕ}
    (hsPrime : s.Prime) (hsLo : 2503 ≤ s) (hsHi : s ≤ 3465) (hsMod : s % 8 = 1 ∨ s % 8 = 3) :
    s ∈ sophieBinaryIndices.take 63 := by
  have hWindow : sophieWindowCheck 2503 963 = true :=
    sophie_window_append (n := 500) (m := 463) sophie_window_first_0 sophie_window_first_1
  have hMem := sophie_index_mem_of_window_check hWindow hsPrime hsLo (by omega) (by omega) hsMod
  have hChecked : (sophieBinaryIndices.all fun u =>
      decide (u ≤ 3465 → u ∈ sophieBinaryIndices.take 63)) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hChecked s hMem)) hsHi

end OMA.Erdos1052Z11SingleNonseedJointResidueCases
