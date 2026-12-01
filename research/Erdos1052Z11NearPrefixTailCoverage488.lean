import Erdos1052Z11NearPrefixRankData488
import Erdos1052Z11NearPrefixTailData488
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearPrefixRankData488

open private nearPrefixCapRows488 from Erdos1052Z11NearPrefixTailData488
open private suffix_cap_antitone from Erdos1052Z11FarFirstSixWeightBounds

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private def stepCheck (k : ℕ) (row : ℕ × ℕ) : Bool :=
  decide (row.2 + nearPrefixTailCap488 (k + 1) row.1 ≤ nearPrefixTailCap488 k (row.1 - 1))

private theorem step_five_checked : (nearPrefixRows488 6).all (stepCheck 5) = true := by
  decide +kernel

private theorem step_six_checked : (nearPrefixRows488 7).all (stepCheck 6) = true := by
  decide +kernel

private theorem step_seven_checked : (nearPrefixRows488 8).all (stepCheck 7) = true := by
  decide +kernel

/-- A row in the next rank and its remaining weight fit within the current
ordered suffix bound. -/
theorem near_prefix_score_le_tail_cap_488 {k x y a : ℕ} (hkLo : 5 ≤ k) (hkHi : k ≤ 7)
    (hxy : x < y) (hRow : (y,a) ∈ nearPrefixRows488 (k + 1)) :
    a + nearPrefixTailCap488 (k + 1) y ≤ nearPrefixTailCap488 k x := by
  have hChecked : (nearPrefixRows488 (k + 1)).all (stepCheck k) = true := by
    interval_cases k
    · exact step_five_checked
    · exact step_six_checked
    · exact step_seven_checked
  have hOfRow := List.all_eq_true.mp hChecked (y,a) hRow
  have hBound : a + nearPrefixTailCap488 (k + 1) y ≤ nearPrefixTailCap488 k (y - 1) :=
    of_decide_eq_true hOfRow
  exact hBound.trans (suffix_cap_antitone (nearPrefixCapRows488 k) (by omega))

@[simp]
theorem near_prefix_tail_cap_eight_488 (x : ℕ) : nearPrefixTailCap488 8 x = 0 :=
  rfl

#print axioms near_prefix_score_le_tail_cap_488
#print axioms near_prefix_tail_cap_eight_488

end OMA.Erdos1052Z11NearPrefixRankData488
