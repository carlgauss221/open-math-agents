import Erdos1052Z11NearExactTenEarlySourceBlocksFirstNear000
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstNear048
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstNear096
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstNear144
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstNear192
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstNear240
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstNear288
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstNear336
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstFarther000
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstFarther048
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstFarther096
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstFarther144
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstFarther192
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstFarther240
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstFarther288
import Erdos1052Z11NearExactTenEarlySourceBlocksFirstFarther336
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondNear000
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondNear048
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondNear096
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondNear144
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondNear192
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondNear240
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondNear288
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondNear336
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondFarther000
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondFarther048
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondFarther096
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondFarther144
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondFarther192
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondFarther240
import Erdos1052Z11NearExactTenEarlySourceBlocksSecondFarther288
import Erdos1052Z11NearMinimumCandidateData

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree coreFloor coreUpper)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable)

set_option maxRecDepth 26000
set_option maxHeartbeats 5000000

private theorem checked_FirstNear (i : Fin (beforeSixthList 57541523965341613 25364273089539473407).length) :
    earlySourceCheck firstNearSourceTree ((beforeSixthList 57541523965341613 25364273089539473407).get i) = true := by
  rw [← early_source_parent_at_index]
  have hI : i.val < 353 := i.isLt
  by_cases hi : i.val < 12
  · exact early_source_check_in_block early_block_FirstNear_000 (by omega) (by omega)
  by_cases hi : i.val < 24
  · exact early_source_check_in_block early_block_FirstNear_012 (by omega) (by omega)
  by_cases hi : i.val < 36
  · exact early_source_check_in_block early_block_FirstNear_024 (by omega) (by omega)
  by_cases hi : i.val < 48
  · exact early_source_check_in_block early_block_FirstNear_036 (by omega) (by omega)
  by_cases hi : i.val < 60
  · exact early_source_check_in_block early_block_FirstNear_048 (by omega) (by omega)
  by_cases hi : i.val < 72
  · exact early_source_check_in_block early_block_FirstNear_060 (by omega) (by omega)
  by_cases hi : i.val < 84
  · exact early_source_check_in_block early_block_FirstNear_072 (by omega) (by omega)
  by_cases hi : i.val < 96
  · exact early_source_check_in_block early_block_FirstNear_084 (by omega) (by omega)
  by_cases hi : i.val < 108
  · exact early_source_check_in_block early_block_FirstNear_096 (by omega) (by omega)
  by_cases hi : i.val < 120
  · exact early_source_check_in_block early_block_FirstNear_108 (by omega) (by omega)
  by_cases hi : i.val < 132
  · exact early_source_check_in_block early_block_FirstNear_120 (by omega) (by omega)
  by_cases hi : i.val < 144
  · exact early_source_check_in_block early_block_FirstNear_132 (by omega) (by omega)
  by_cases hi : i.val < 156
  · exact early_source_check_in_block early_block_FirstNear_144 (by omega) (by omega)
  by_cases hi : i.val < 168
  · exact early_source_check_in_block early_block_FirstNear_156 (by omega) (by omega)
  by_cases hi : i.val < 180
  · exact early_source_check_in_block early_block_FirstNear_168 (by omega) (by omega)
  by_cases hi : i.val < 192
  · exact early_source_check_in_block early_block_FirstNear_180 (by omega) (by omega)
  by_cases hi : i.val < 204
  · exact early_source_check_in_block early_block_FirstNear_192 (by omega) (by omega)
  by_cases hi : i.val < 216
  · exact early_source_check_in_block early_block_FirstNear_204 (by omega) (by omega)
  by_cases hi : i.val < 228
  · exact early_source_check_in_block early_block_FirstNear_216 (by omega) (by omega)
  by_cases hi : i.val < 240
  · exact early_source_check_in_block early_block_FirstNear_228 (by omega) (by omega)
  by_cases hi : i.val < 252
  · exact early_source_check_in_block early_block_FirstNear_240 (by omega) (by omega)
  by_cases hi : i.val < 264
  · exact early_source_check_in_block early_block_FirstNear_252 (by omega) (by omega)
  by_cases hi : i.val < 276
  · exact early_source_check_in_block early_block_FirstNear_264 (by omega) (by omega)
  by_cases hi : i.val < 288
  · exact early_source_check_in_block early_block_FirstNear_276 (by omega) (by omega)
  by_cases hi : i.val < 300
  · exact early_source_check_in_block early_block_FirstNear_288 (by omega) (by omega)
  by_cases hi : i.val < 312
  · exact early_source_check_in_block early_block_FirstNear_300 (by omega) (by omega)
  by_cases hi : i.val < 324
  · exact early_source_check_in_block early_block_FirstNear_312 (by omega) (by omega)
  by_cases hi : i.val < 336
  · exact early_source_check_in_block early_block_FirstNear_324 (by omega) (by omega)
  by_cases hi : i.val < 348
  · exact early_source_check_in_block early_block_FirstNear_336 (by omega) (by omega)
  exact early_source_check_in_block early_block_FirstNear_348 (by omega) (by omega)

private theorem checked_FirstFarther (i : Fin (beforeSixthList 57541523965341613 40509232342592651263).length) :
    earlySourceCheck firstFartherSourceTree ((beforeSixthList 57541523965341613 40509232342592651263).get i) = true := by
  rw [← early_source_parent_at_index]
  have hI : i.val < 347 := i.isLt
  by_cases hi : i.val < 12
  · exact early_source_check_in_block early_block_FirstFarther_000 (by omega) (by omega)
  by_cases hi : i.val < 24
  · exact early_source_check_in_block early_block_FirstFarther_012 (by omega) (by omega)
  by_cases hi : i.val < 36
  · exact early_source_check_in_block early_block_FirstFarther_024 (by omega) (by omega)
  by_cases hi : i.val < 48
  · exact early_source_check_in_block early_block_FirstFarther_036 (by omega) (by omega)
  by_cases hi : i.val < 60
  · exact early_source_check_in_block early_block_FirstFarther_048 (by omega) (by omega)
  by_cases hi : i.val < 72
  · exact early_source_check_in_block early_block_FirstFarther_060 (by omega) (by omega)
  by_cases hi : i.val < 84
  · exact early_source_check_in_block early_block_FirstFarther_072 (by omega) (by omega)
  by_cases hi : i.val < 96
  · exact early_source_check_in_block early_block_FirstFarther_084 (by omega) (by omega)
  by_cases hi : i.val < 108
  · exact early_source_check_in_block early_block_FirstFarther_096 (by omega) (by omega)
  by_cases hi : i.val < 120
  · exact early_source_check_in_block early_block_FirstFarther_108 (by omega) (by omega)
  by_cases hi : i.val < 132
  · exact early_source_check_in_block early_block_FirstFarther_120 (by omega) (by omega)
  by_cases hi : i.val < 144
  · exact early_source_check_in_block early_block_FirstFarther_132 (by omega) (by omega)
  by_cases hi : i.val < 156
  · exact early_source_check_in_block early_block_FirstFarther_144 (by omega) (by omega)
  by_cases hi : i.val < 168
  · exact early_source_check_in_block early_block_FirstFarther_156 (by omega) (by omega)
  by_cases hi : i.val < 180
  · exact early_source_check_in_block early_block_FirstFarther_168 (by omega) (by omega)
  by_cases hi : i.val < 192
  · exact early_source_check_in_block early_block_FirstFarther_180 (by omega) (by omega)
  by_cases hi : i.val < 204
  · exact early_source_check_in_block early_block_FirstFarther_192 (by omega) (by omega)
  by_cases hi : i.val < 216
  · exact early_source_check_in_block early_block_FirstFarther_204 (by omega) (by omega)
  by_cases hi : i.val < 228
  · exact early_source_check_in_block early_block_FirstFarther_216 (by omega) (by omega)
  by_cases hi : i.val < 240
  · exact early_source_check_in_block early_block_FirstFarther_228 (by omega) (by omega)
  by_cases hi : i.val < 252
  · exact early_source_check_in_block early_block_FirstFarther_240 (by omega) (by omega)
  by_cases hi : i.val < 264
  · exact early_source_check_in_block early_block_FirstFarther_252 (by omega) (by omega)
  by_cases hi : i.val < 276
  · exact early_source_check_in_block early_block_FirstFarther_264 (by omega) (by omega)
  by_cases hi : i.val < 288
  · exact early_source_check_in_block early_block_FirstFarther_276 (by omega) (by omega)
  by_cases hi : i.val < 300
  · exact early_source_check_in_block early_block_FirstFarther_288 (by omega) (by omega)
  by_cases hi : i.val < 312
  · exact early_source_check_in_block early_block_FirstFarther_300 (by omega) (by omega)
  by_cases hi : i.val < 324
  · exact early_source_check_in_block early_block_FirstFarther_312 (by omega) (by omega)
  by_cases hi : i.val < 336
  · exact early_source_check_in_block early_block_FirstFarther_324 (by omega) (by omega)
  exact early_source_check_in_block early_block_FirstFarther_336 (by omega) (by omega)

private theorem checked_SecondNear (i : Fin (beforeSixthList 57541523968855453 25364273089539473407).length) :
    earlySourceCheck secondNearSourceTree ((beforeSixthList 57541523968855453 25364273089539473407).get i) = true := by
  rw [← early_source_parent_at_index]
  have hI : i.val < 343 := i.isLt
  by_cases hi : i.val < 12
  · exact early_source_check_in_block early_block_SecondNear_000 (by omega) (by omega)
  by_cases hi : i.val < 24
  · exact early_source_check_in_block early_block_SecondNear_012 (by omega) (by omega)
  by_cases hi : i.val < 36
  · exact early_source_check_in_block early_block_SecondNear_024 (by omega) (by omega)
  by_cases hi : i.val < 48
  · exact early_source_check_in_block early_block_SecondNear_036 (by omega) (by omega)
  by_cases hi : i.val < 60
  · exact early_source_check_in_block early_block_SecondNear_048 (by omega) (by omega)
  by_cases hi : i.val < 72
  · exact early_source_check_in_block early_block_SecondNear_060 (by omega) (by omega)
  by_cases hi : i.val < 84
  · exact early_source_check_in_block early_block_SecondNear_072 (by omega) (by omega)
  by_cases hi : i.val < 96
  · exact early_source_check_in_block early_block_SecondNear_084 (by omega) (by omega)
  by_cases hi : i.val < 108
  · exact early_source_check_in_block early_block_SecondNear_096 (by omega) (by omega)
  by_cases hi : i.val < 120
  · exact early_source_check_in_block early_block_SecondNear_108 (by omega) (by omega)
  by_cases hi : i.val < 132
  · exact early_source_check_in_block early_block_SecondNear_120 (by omega) (by omega)
  by_cases hi : i.val < 144
  · exact early_source_check_in_block early_block_SecondNear_132 (by omega) (by omega)
  by_cases hi : i.val < 156
  · exact early_source_check_in_block early_block_SecondNear_144 (by omega) (by omega)
  by_cases hi : i.val < 168
  · exact early_source_check_in_block early_block_SecondNear_156 (by omega) (by omega)
  by_cases hi : i.val < 180
  · exact early_source_check_in_block early_block_SecondNear_168 (by omega) (by omega)
  by_cases hi : i.val < 192
  · exact early_source_check_in_block early_block_SecondNear_180 (by omega) (by omega)
  by_cases hi : i.val < 204
  · exact early_source_check_in_block early_block_SecondNear_192 (by omega) (by omega)
  by_cases hi : i.val < 216
  · exact early_source_check_in_block early_block_SecondNear_204 (by omega) (by omega)
  by_cases hi : i.val < 228
  · exact early_source_check_in_block early_block_SecondNear_216 (by omega) (by omega)
  by_cases hi : i.val < 240
  · exact early_source_check_in_block early_block_SecondNear_228 (by omega) (by omega)
  by_cases hi : i.val < 252
  · exact early_source_check_in_block early_block_SecondNear_240 (by omega) (by omega)
  by_cases hi : i.val < 264
  · exact early_source_check_in_block early_block_SecondNear_252 (by omega) (by omega)
  by_cases hi : i.val < 276
  · exact early_source_check_in_block early_block_SecondNear_264 (by omega) (by omega)
  by_cases hi : i.val < 288
  · exact early_source_check_in_block early_block_SecondNear_276 (by omega) (by omega)
  by_cases hi : i.val < 300
  · exact early_source_check_in_block early_block_SecondNear_288 (by omega) (by omega)
  by_cases hi : i.val < 312
  · exact early_source_check_in_block early_block_SecondNear_300 (by omega) (by omega)
  by_cases hi : i.val < 324
  · exact early_source_check_in_block early_block_SecondNear_312 (by omega) (by omega)
  by_cases hi : i.val < 336
  · exact early_source_check_in_block early_block_SecondNear_324 (by omega) (by omega)
  exact early_source_check_in_block early_block_SecondNear_336 (by omega) (by omega)

private theorem checked_SecondFarther (i : Fin (beforeSixthList 57541523968855453 40509232342592651263).length) :
    earlySourceCheck secondFartherSourceTree ((beforeSixthList 57541523968855453 40509232342592651263).get i) = true := by
  rw [← early_source_parent_at_index]
  have hI : i.val < 333 := i.isLt
  by_cases hi : i.val < 12
  · exact early_source_check_in_block early_block_SecondFarther_000 (by omega) (by omega)
  by_cases hi : i.val < 24
  · exact early_source_check_in_block early_block_SecondFarther_012 (by omega) (by omega)
  by_cases hi : i.val < 36
  · exact early_source_check_in_block early_block_SecondFarther_024 (by omega) (by omega)
  by_cases hi : i.val < 48
  · exact early_source_check_in_block early_block_SecondFarther_036 (by omega) (by omega)
  by_cases hi : i.val < 60
  · exact early_source_check_in_block early_block_SecondFarther_048 (by omega) (by omega)
  by_cases hi : i.val < 72
  · exact early_source_check_in_block early_block_SecondFarther_060 (by omega) (by omega)
  by_cases hi : i.val < 84
  · exact early_source_check_in_block early_block_SecondFarther_072 (by omega) (by omega)
  by_cases hi : i.val < 96
  · exact early_source_check_in_block early_block_SecondFarther_084 (by omega) (by omega)
  by_cases hi : i.val < 108
  · exact early_source_check_in_block early_block_SecondFarther_096 (by omega) (by omega)
  by_cases hi : i.val < 120
  · exact early_source_check_in_block early_block_SecondFarther_108 (by omega) (by omega)
  by_cases hi : i.val < 132
  · exact early_source_check_in_block early_block_SecondFarther_120 (by omega) (by omega)
  by_cases hi : i.val < 144
  · exact early_source_check_in_block early_block_SecondFarther_132 (by omega) (by omega)
  by_cases hi : i.val < 156
  · exact early_source_check_in_block early_block_SecondFarther_144 (by omega) (by omega)
  by_cases hi : i.val < 168
  · exact early_source_check_in_block early_block_SecondFarther_156 (by omega) (by omega)
  by_cases hi : i.val < 180
  · exact early_source_check_in_block early_block_SecondFarther_168 (by omega) (by omega)
  by_cases hi : i.val < 192
  · exact early_source_check_in_block early_block_SecondFarther_180 (by omega) (by omega)
  by_cases hi : i.val < 204
  · exact early_source_check_in_block early_block_SecondFarther_192 (by omega) (by omega)
  by_cases hi : i.val < 216
  · exact early_source_check_in_block early_block_SecondFarther_204 (by omega) (by omega)
  by_cases hi : i.val < 228
  · exact early_source_check_in_block early_block_SecondFarther_216 (by omega) (by omega)
  by_cases hi : i.val < 240
  · exact early_source_check_in_block early_block_SecondFarther_228 (by omega) (by omega)
  by_cases hi : i.val < 252
  · exact early_source_check_in_block early_block_SecondFarther_240 (by omega) (by omega)
  by_cases hi : i.val < 264
  · exact early_source_check_in_block early_block_SecondFarther_252 (by omega) (by omega)
  by_cases hi : i.val < 276
  · exact early_source_check_in_block early_block_SecondFarther_264 (by omega) (by omega)
  by_cases hi : i.val < 288
  · exact early_source_check_in_block early_block_SecondFarther_276 (by omega) (by omega)
  by_cases hi : i.val < 300
  · exact early_source_check_in_block early_block_SecondFarther_288 (by omega) (by omega)
  by_cases hi : i.val < 312
  · exact early_source_check_in_block early_block_SecondFarther_300 (by omega) (by omega)
  by_cases hi : i.val < 324
  · exact early_source_check_in_block early_block_SecondFarther_312 (by omega) (by omega)
  exact early_source_check_in_block early_block_SecondFarther_324 (by omega) (by omega)

private theorem source_parent_checked {b c d : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ beforeSixthTable b c) : earlySourceCheck (earlySourceTree b c) d = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hd)
  rw [← hi]
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact checked_FirstNear i
  · exact checked_FirstFarther i
  · exact checked_SecondNear i
  · exact checked_SecondFarther i

theorem early_source_tree_valid {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (earlySourceTree b c).valid coreFloor coreUpper = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact firstNearSourceTree_valid
  · exact firstFartherSourceTree_valid
  · exact secondNearSourceTree_valid
  · exact secondFartherSourceTree_valid

/-- The early-source tree covers all prescribed one-source forms in the interval. -/
theorem early_source_mem {b c d x a j : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ beforeSixthTable b c) (hxLo : coreFloor < x) (hxHi : x < coreUpper)
    (ha : 1 ≤ a) (hA : a ≤ 31) (hJ : j ≤ 8) (hShape : x + 1 = 2 ^ a * 11 ^ j * d) :
    x ∈ (earlySourceTree b c).toList := by
  have hRows := (Bool.and_eq_true_iff.mp (source_parent_checked hb hc hd)).1
  have hRow := List.all_eq_true.mp hRows j (List.mem_range.mpr (by omega))
  exact CoreTree.row_covered hxLo hxHi ha hA hShape hRow

/-- The same tree covers the allowed mixed source form in the interval. -/
theorem early_mixed_source_mem {b c d x : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ beforeSixthTable b c) (hxLo : coreFloor < x) (hxHi : x < coreUpper)
    (hShape : x + 1 = 2 * d * 907039141) : x ∈ (earlySourceTree b c).toList := by
  have h := (Bool.and_eq_true_iff.mp (source_parent_checked hb hc hd)).2
  unfold earlyMixedSourceCheck at h
  rw [← hShape, Nat.add_sub_cancel, if_pos ⟨hxLo, hxHi⟩] at h
  exact CoreTree.mem_of_contains h

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
