import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup1
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup2
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup3
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup4
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup5
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup6
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup7
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup8
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup9
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup10
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup11
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup12
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup13
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup14
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup15
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup16
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup17
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup18
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup19
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup20
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup21
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup22
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup23
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup24
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup25
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup26
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup27
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup28
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup29
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup30
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup31
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup32
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloGroup33

namespace OMA.Erdos1052Z11NearExactTwelveSeventhSourceCache

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem checked_solo_index (i : ℕ) (hi : i < seventhSourceCacheSoloRows.length) :
    seventhSourceCacheSoloRowCheck seventhSourceCacheSoloRows[i] = true := by
  by_cases h1 : i < 8
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_1 hi (Nat.zero_le i) h1
  by_cases h2 : i < 16
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 24
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 32
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 40
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_5 hi (Nat.le_of_not_gt h4) h5
  by_cases h6 : i < 48
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_6 hi (Nat.le_of_not_gt h5) h6
  by_cases h7 : i < 56
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_7 hi (Nat.le_of_not_gt h6) h7
  by_cases h8 : i < 64
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_8 hi (Nat.le_of_not_gt h7) h8
  by_cases h9 : i < 72
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_9 hi (Nat.le_of_not_gt h8) h9
  by_cases h10 : i < 80
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_10 hi (Nat.le_of_not_gt h9) h10
  by_cases h11 : i < 88
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_11 hi (Nat.le_of_not_gt h10) h11
  by_cases h12 : i < 96
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_12 hi (Nat.le_of_not_gt h11) h12
  by_cases h13 : i < 104
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_13 hi (Nat.le_of_not_gt h12) h13
  by_cases h14 : i < 112
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_14 hi (Nat.le_of_not_gt h13) h14
  by_cases h15 : i < 120
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_15 hi (Nat.le_of_not_gt h14) h15
  by_cases h16 : i < 128
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_16 hi (Nat.le_of_not_gt h15) h16
  by_cases h17 : i < 136
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_17 hi (Nat.le_of_not_gt h16) h17
  by_cases h18 : i < 144
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_18 hi (Nat.le_of_not_gt h17) h18
  by_cases h19 : i < 152
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_19 hi (Nat.le_of_not_gt h18) h19
  by_cases h20 : i < 160
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_20 hi (Nat.le_of_not_gt h19) h20
  by_cases h21 : i < 168
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_21 hi (Nat.le_of_not_gt h20) h21
  by_cases h22 : i < 176
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_22 hi (Nat.le_of_not_gt h21) h22
  by_cases h23 : i < 184
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_23 hi (Nat.le_of_not_gt h22) h23
  by_cases h24 : i < 192
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_24 hi (Nat.le_of_not_gt h23) h24
  by_cases h25 : i < 200
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_25 hi (Nat.le_of_not_gt h24) h25
  by_cases h26 : i < 208
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_26 hi (Nat.le_of_not_gt h25) h26
  by_cases h27 : i < 216
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_27 hi (Nat.le_of_not_gt h26) h27
  by_cases h28 : i < 224
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_28 hi (Nat.le_of_not_gt h27) h28
  by_cases h29 : i < 232
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_29 hi (Nat.le_of_not_gt h28) h29
  by_cases h30 : i < 240
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_30 hi (Nat.le_of_not_gt h29) h30
  by_cases h31 : i < 248
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_31 hi (Nat.le_of_not_gt h30) h31
  by_cases h32 : i < 256
  · exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_32 hi (Nat.le_of_not_gt h31) h32
  exact seventh_source_cache_solo_row_of_group seventh_source_cache_solo_group_33 hi (Nat.le_of_not_gt h32) hi

theorem seventh_source_cache_solo_row_eq (row : ℕ × List ℕ) (hRow : row ∈ seventhSourceCacheSoloRows) :
    seventhSourceCacheSoloRowCheck row = true := by
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hRow
  exact hAt ▸ checked_solo_index i hi

end OMA.Erdos1052Z11NearExactTwelveSeventhSourceCache
