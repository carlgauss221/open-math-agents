import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloChecks
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstNear1
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstNear2
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstNear3
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstNear4
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstNear5
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstNear6
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstNear7
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstFarther1
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstFarther2
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstFarther3
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstFarther4
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstFarther5
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstFarther6
import Erdos1052Z11NearExactTwelveSeventhSourceCacheFirstFarther7
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSecondNear1
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSecondNear2
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSecondNear3
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSecondNear4
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSecondNear5
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSecondNear6
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSecondFarther1
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSecondFarther2
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSecondFarther3
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSecondFarther4
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSecondFarther5

namespace OMA.Erdos1052Z11NearExactTwelveSeventhSourceCache

open OMA.Erdos1052Z11NearExactTwelveSeventhSourceCandidates (nearExactTwelveSeventhSourceCandidates)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

private theorem firstNear_checked_block (i : ℕ)
    (hi : i < (seventhSourceCacheBlocks 57541523965341613 25364273089539473407).length) :
    ((seventhSourceCacheBlocks 57541523965341613 25364273089539473407)[i]).all (seventhSourceCacheRowCheck 57541523965341613 25364273089539473407) = true := by
  by_cases h1 : i < 1
  · exact seventh_source_cache_block_of_group firstNear_cache_group_1 hi (Nat.zero_le i) h1
  by_cases h2 : i < 5
  · exact seventh_source_cache_block_of_group firstNear_cache_group_2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 9
  · exact seventh_source_cache_block_of_group firstNear_cache_group_3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 13
  · exact seventh_source_cache_block_of_group firstNear_cache_group_4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 17
  · exact seventh_source_cache_block_of_group firstNear_cache_group_5 hi (Nat.le_of_not_gt h4) h5
  by_cases h6 : i < 21
  · exact seventh_source_cache_block_of_group firstNear_cache_group_6 hi (Nat.le_of_not_gt h5) h6
  exact seventh_source_cache_block_of_group firstNear_cache_group_7 hi (Nat.le_of_not_gt h6) hi

private theorem firstFarther_checked_block (i : ℕ)
    (hi : i < (seventhSourceCacheBlocks 57541523965341613 40509232342592651263).length) :
    ((seventhSourceCacheBlocks 57541523965341613 40509232342592651263)[i]).all (seventhSourceCacheRowCheck 57541523965341613 40509232342592651263) = true := by
  by_cases h1 : i < 1
  · exact seventh_source_cache_block_of_group firstFarther_cache_group_1 hi (Nat.zero_le i) h1
  by_cases h2 : i < 5
  · exact seventh_source_cache_block_of_group firstFarther_cache_group_2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 9
  · exact seventh_source_cache_block_of_group firstFarther_cache_group_3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 13
  · exact seventh_source_cache_block_of_group firstFarther_cache_group_4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 17
  · exact seventh_source_cache_block_of_group firstFarther_cache_group_5 hi (Nat.le_of_not_gt h4) h5
  by_cases h6 : i < 21
  · exact seventh_source_cache_block_of_group firstFarther_cache_group_6 hi (Nat.le_of_not_gt h5) h6
  exact seventh_source_cache_block_of_group firstFarther_cache_group_7 hi (Nat.le_of_not_gt h6) hi

private theorem secondNear_checked_block (i : ℕ)
    (hi : i < (seventhSourceCacheBlocks 57541523968855453 25364273089539473407).length) :
    ((seventhSourceCacheBlocks 57541523968855453 25364273089539473407)[i]).all (seventhSourceCacheRowCheck 57541523968855453 25364273089539473407) = true := by
  by_cases h1 : i < 1
  · exact seventh_source_cache_block_of_group secondNear_cache_group_1 hi (Nat.zero_le i) h1
  by_cases h2 : i < 5
  · exact seventh_source_cache_block_of_group secondNear_cache_group_2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 9
  · exact seventh_source_cache_block_of_group secondNear_cache_group_3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 13
  · exact seventh_source_cache_block_of_group secondNear_cache_group_4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 17
  · exact seventh_source_cache_block_of_group secondNear_cache_group_5 hi (Nat.le_of_not_gt h4) h5
  exact seventh_source_cache_block_of_group secondNear_cache_group_6 hi (Nat.le_of_not_gt h5) hi

private theorem secondFarther_checked_block (i : ℕ)
    (hi : i < (seventhSourceCacheBlocks 57541523968855453 40509232342592651263).length) :
    ((seventhSourceCacheBlocks 57541523968855453 40509232342592651263)[i]).all (seventhSourceCacheRowCheck 57541523968855453 40509232342592651263) = true := by
  by_cases h1 : i < 1
  · exact seventh_source_cache_block_of_group secondFarther_cache_group_1 hi (Nat.zero_le i) h1
  by_cases h2 : i < 5
  · exact seventh_source_cache_block_of_group secondFarther_cache_group_2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 9
  · exact seventh_source_cache_block_of_group secondFarther_cache_group_3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 13
  · exact seventh_source_cache_block_of_group secondFarther_cache_group_4 hi (Nat.le_of_not_gt h3) h4
  exact seventh_source_cache_block_of_group secondFarther_cache_group_5 hi (Nat.le_of_not_gt h4) hi

private theorem checked_block (b c i : ℕ) (hi : i < (seventhSourceCacheBlocks b c).length) :
    ((seventhSourceCacheBlocks b c)[i]).all (seventhSourceCacheRowCheck b c) = true := by
  by_cases hFirstNear : b = 57541523965341613 ∧ c = 25364273089539473407
  · obtain ⟨rfl, rfl⟩ := hFirstNear
    exact firstNear_checked_block i hi
  by_cases hFirstFarther : b = 57541523965341613 ∧ c = 40509232342592651263
  · obtain ⟨rfl, rfl⟩ := hFirstFarther
    exact firstFarther_checked_block i hi
  by_cases hSecondNear : b = 57541523968855453 ∧ c = 25364273089539473407
  · obtain ⟨rfl, rfl⟩ := hSecondNear
    exact secondNear_checked_block i hi
  by_cases hSecondFarther : b = 57541523968855453 ∧ c = 40509232342592651263
  · obtain ⟨rfl, rfl⟩ := hSecondFarther
    exact secondFarther_checked_block i hi
  · simp only [seventhSourceCacheBlocks, if_neg hFirstNear, if_neg hFirstFarther,
      if_neg hSecondNear, if_neg hSecondFarther, List.length_nil, Nat.not_lt_zero] at hi

/-- Every successful lookup gives the exact seventh-source catalog for its parent. -/
theorem seventh_source_cache_correct {b c i : ℕ} {row : ℕ × List ℕ}
    (hAt : seventhSourceCacheAt b c i = some row) :
    row.2.toFinset = nearExactTwelveSeventhSourceCandidates b c row.1 := by
  unfold seventhSourceCacheAt at hAt
  obtain ⟨block, hBlock, hRow⟩ := Option.bind_eq_some_iff.mp hAt
  obtain ⟨hI, hBlockEq⟩ := List.getElem?_eq_some_iff.mp hBlock
  obtain ⟨hJ, hRowEq⟩ := List.getElem?_eq_some_iff.mp hRow
  have hChecked := checked_block b c (i / 8) hI
  rw [hBlockEq] at hChecked
  exact seventh_source_cache_row_correct_of_check seventh_source_cache_solo_row_eq
    (List.all_eq_true.mp hChecked row
    (hRowEq ▸ List.getElem_mem hJ))

end OMA.Erdos1052Z11NearExactTwelveSeventhSourceCache
