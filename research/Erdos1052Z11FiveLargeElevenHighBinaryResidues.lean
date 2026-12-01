import Erdos1052Z11NearFiveLargeAtTwentyExponents
import Erdos1052Z11FarFiveLargeAtTwentyExponents
import Erdos1052Z11FiveLargeElevenResidueWindows00To00
import Erdos1052Z11FiveLargeElevenResidueWindows01To04
import Erdos1052Z11FiveLargeElevenResidueWindows05To08
import Erdos1052Z11FiveLargeElevenResidueWindows09To12
import Erdos1052Z11FiveLargeElevenResidueWindows13To16
import Erdos1052Z11FiveLargeElevenResidueWindows17To20
import Erdos1052Z11FiveLargeElevenResidueWindows21To22

namespace OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues

open OMA.Erdos1052Z11NearFiveLargeAtTwentyExponents (nearFiveLargeAtTwentyElevenHalfIndices)
open OMA.Erdos1052Z11FarFiveLargeAtTwentyExponents (farFiveLargeAtTwentyElevenHalfIndices)

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 60000

private theorem windows_checked {i : ℕ} (hi : i < 23) :
    checkElevenResidueWindow (1024 * i) 1024 = true := by
  interval_cases i
  · exact residue_window_checked_00
  · exact residue_window_checked_01
  · exact residue_window_checked_02
  · exact residue_window_checked_03
  · exact residue_window_checked_04
  · exact residue_window_checked_05
  · exact residue_window_checked_06
  · exact residue_window_checked_07
  · exact residue_window_checked_08
  · exact residue_window_checked_09
  · exact residue_window_checked_10
  · exact residue_window_checked_11
  · exact residue_window_checked_12
  · exact residue_window_checked_13
  · exact residue_window_checked_14
  · exact residue_window_checked_15
  · exact residue_window_checked_16
  · exact residue_window_checked_17
  · exact residue_window_checked_18
  · exact residue_window_checked_19
  · exact residue_window_checked_20
  · exact residue_window_checked_21
  · exact residue_window_checked_22

private theorem bound_at {t M cap : ℕ} (ht : t ≤ 22891)
    (hRow : (M,cap) ∈ elevenResidueBounds) (hMod : M ∣ 2 ^ 4916) :
    (11 : ℕ) ^ (2*t) % M + cap < M := by
  have hBlock : t / 1024 < 23 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < (1024 : ℕ))).mpr (by omega)
  have hCut := eleven_residue_of_checked_window (windows_checked hBlock)
    (Nat.mod_lt t (by decide : 0 < (1024 : ℕ))) hRow hMod
  rw [Nat.div_add_mod t 1024] at hCut
  exact hCut

private theorem near_index_le {t : ℕ} (ht : t ∈ nearFiveLargeAtTwentyElevenHalfIndices) :
    t ≤ 22891 :=
  (Finset.mem_filter.mp ht).2

private theorem far_index_le {t : ℕ} (ht : t ∈ farFiveLargeAtTwentyElevenHalfIndices) :
    t ≤ 21109 :=
  (Finset.mem_filter.mp ht).2

/-- The original close-profile residue bound. -/
theorem near_five_large_eleven_high_binary_residue_of_mem {t : ℕ}
    (ht : t ∈ nearFiveLargeAtTwentyElevenHalfIndices) :
    (11 : ℕ) ^ (2 * t) % 2 ^ 4350 + 10 ^ 1295 < 2 ^ 4350 := by
  apply bound_at (near_index_le ht)
  · rw [elevenResidueBounds]
    exact List.mem_cons_self
  · exact pow_dvd_pow 2 (by decide)

/-- The original distant-profile residue bound. -/
theorem far_five_large_eleven_high_binary_residue_of_mem {t : ℕ}
    (ht : t ∈ farFiveLargeAtTwentyElevenHalfIndices) :
    (11 : ℕ) ^ (2 * t) % 2 ^ 4000 + 10 ^ 1179 < 2 ^ 4000 := by
  apply bound_at ((far_index_le ht).trans (by decide))
  · rw [elevenResidueBounds]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact pow_dvd_pow 2 (by decide)

private theorem count_dependent_rows {k : ℕ} (hk : k ≤ 15) :
    (2 ^ (2681 + 149*k), 10 ^ (747 + 45*k)) ∈ elevenResidueBounds ∧
      (2 ^ (1349 + 149*k), 10 ^ (348 + 45*k)) ∈ elevenResidueBounds := by
  have hIndex : k ∈ List.range 16 := List.mem_range.mpr (by omega)
  rw [elevenResidueBounds]
  refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_),
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)⟩
  · exact List.mem_flatMap.mpr ⟨k,hIndex,List.mem_cons_self⟩
  · exact List.mem_flatMap.mpr ⟨k,hIndex,List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- With one large prime outside the seeds, the correction fits at each
possible count of small eleven-seed factors. -/
theorem near_five_large_single_nonseed_eleven_residue_of_mem {t k : ℕ}
    (ht : t ∈ nearFiveLargeAtTwentyElevenHalfIndices) (hk : k ≤ 15) :
    (11 : ℕ) ^ (2 * t) % 2 ^ (2681 + 149*k) + 10 ^ (747 + 45*k) <
      2 ^ (2681 + 149*k) :=
  bound_at (near_index_le ht) (count_dependent_rows hk).1 (pow_dvd_pow 2 (by omega))

/-- The corresponding correction still fits with two large primes outside
the seeds and the smaller cofactor cap. -/
theorem near_five_large_two_nonseeds_eleven_residue_of_mem {t k : ℕ}
    (ht : t ∈ nearFiveLargeAtTwentyElevenHalfIndices) (hk : k ≤ 15) :
    (11 : ℕ) ^ (2 * t) % 2 ^ (1349 + 149*k) + 10 ^ (348 + 45*k) <
      2 ^ (1349 + 149*k) :=
  bound_at (near_index_le ht) (count_dependent_rows hk).2 (pow_dvd_pow 2 (by omega))

#print axioms near_five_large_eleven_high_binary_residue_of_mem
#print axioms far_five_large_eleven_high_binary_residue_of_mem
#print axioms near_five_large_single_nonseed_eleven_residue_of_mem
#print axioms near_five_large_two_nonseeds_eleven_residue_of_mem

end OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues
