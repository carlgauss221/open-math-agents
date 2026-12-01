import Erdos1052Z11LowElevenSuccessorWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSupplierEarlyWindowGap

open private successorGapCheck impossible_of_gap_check from Erdos1052Z11LowElevenSuccessorWeight

set_option exponentiation.threshold 8000
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def correctionExponent (e t : ℕ) : ℕ := 346 * e / 100 + 3 - t

private theorem no_link_of_gap_window {start count t e y a r : ℕ}
    (hStart : start % 4 = 2)
    (hChecked : (List.range count).all (fun i =>
      let u := start + 4 * i
      successorGapCheck u t (correctionExponent u t)) = true)
    (hLo : start ≤ e) (hHi : e < start + 4 * count) (he : e % 4 = 2)
    (hy : 1 ≤ y) (hSeed : a * y = 1 + 11 ^ e) (hDiv : r ∣ y + 1)
    (hPow : (2 : ℕ) ^ (t + 1) ∣ r + 1) : False := by
  let i := (e - start) / 4
  have hi : i < count := by dsimp only [i]; omega
  have heEq : e = start + 4 * i := by dsimp only [i]; omega
  have hRow : successorGapCheck (start + 4 * i) t
      (correctionExponent (start + 4 * i) t) = true :=
    List.all_eq_true.mp hChecked i (List.mem_range.mpr hi)
  rw [← heEq] at hRow
  exact impossible_of_gap_check hRow hy hSeed hDiv hPow

private theorem checked_common_window :
    (List.range 217).all (fun i =>
      let e := 1138 + 4 * i
      successorGapCheck e 3466 (correctionExponent e 3466)) = true := by
  decide +kernel

/-- An eleven seed below 2006 provides no successor at binary weight 3467
in the checked exponent interval. -/
theorem eleven_weight_lt_3467_below_2006 {e y r a : ℕ}
    (hLo : 1138 ≤ e) (hHi : e < 2006) (he : e % 4 = 2)
    (hy : 1 ≤ y) (hSeed : a * y = 1 + 11 ^ e) (hDiv : r ∣ y + 1)
    (hPow : (2 : ℕ) ^ 3467 ∣ r + 1) : False :=
  no_link_of_gap_window (by decide) checked_common_window hLo hHi he hy hSeed hDiv hPow

#print axioms eleven_weight_lt_3467_below_2006

end OMA.Erdos1052Z11ElevenSupplierEarlyWindowGap
