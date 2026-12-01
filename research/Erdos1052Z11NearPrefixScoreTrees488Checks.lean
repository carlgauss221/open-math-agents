import Erdos1052Z11NearPrefixScoreTreeRank5Checks488
import Erdos1052Z11NearPrefixScoreTreeRank6Checks488
import Erdos1052Z11NearPrefixScoreTreeRank7Checks488
import Erdos1052Z11NearPrefixScoreTreeRank8Checks488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearPrefixRankData488 (nearPrefixRows488 nearPrefixTailCap488)

theorem near_prefix_score_tree_valid_488 {k : ℕ} (hkLo : 5 ≤ k) (hkHi : k ≤ 8) :
    (nearPrefixScoreTree488 k).valid = true := by
  have hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact near_prefix_tree_rank5_valid_488
  · exact near_prefix_tree_rank6_valid_488
  · exact near_prefix_tree_rank7_valid_488
  · exact near_prefix_tree_rank8_valid_488

theorem near_prefix_score_tree_rows_488 {k : ℕ} (hkLo : 5 ≤ k) (hkHi : k ≤ 8) :
    (nearPrefixScoreTree488 k).rows.map (fun row => (row.1,row.2.1)) = nearPrefixRows488 k := by
  have hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact near_prefix_tree_rank5_rows_488
  · exact near_prefix_tree_rank6_rows_488
  · exact near_prefix_tree_rank7_rows_488
  · exact near_prefix_tree_rank8_rows_488

theorem near_prefix_score_tree_scores_488 {k : ℕ} (hkLo : 5 ≤ k) (hkHi : k ≤ 8) :
    (nearPrefixScoreTree488 k).rows.all
      (fun row => decide (row.2.2 = row.2.1 + nearPrefixTailCap488 k row.1)) = true := by
  have hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact near_prefix_tree_rank5_scores_488
  · exact near_prefix_tree_rank6_scores_488
  · exact near_prefix_tree_rank7_scores_488
  · exact near_prefix_tree_rank8_scores_488

theorem near_prefix_scored_row_mem_488 {k x a : ℕ} (hkLo : 5 ≤ k) (hkHi : k ≤ 8)
    (hRow : (x,a) ∈ nearPrefixRows488 k) :
    (x,a,a+nearPrefixTailCap488 k x) ∈ (nearPrefixScoreTree488 k).rows := by
  rw [← near_prefix_score_tree_rows_488 hkLo hkHi] at hRow
  obtain ⟨⟨z,w,score⟩, hIn, hEq⟩ := List.mem_map.mp hRow
  change (z,w) = (x,a) at hEq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hEq
  have hs : score = w + nearPrefixTailCap488 k z :=
    of_decide_eq_true (List.all_eq_true.mp (near_prefix_score_tree_scores_488 hkLo hkHi)
      (z,w,score) hIn)
  simpa only [hs] using hIn

#print axioms near_prefix_score_tree_valid_488
#print axioms near_prefix_scored_row_mem_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
