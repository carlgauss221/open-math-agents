import Erdos1052Z11NearSophieCofactorGridPage0
import Erdos1052Z11NearSophieCofactorGridPage1
import Erdos1052Z11NearSophieCofactorGridPage2
import Erdos1052Z11NearSophieCofactorGridPage3
import Erdos1052Z11NearSophieCofactorGridPage4

namespace OMA.Erdos1052Z11NearSophieCofactorGrid

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

open private residue_of_check validAtIndex checkChunk check_chunk_at from Erdos1052Z11NearSophieCofactorGridData

open private chunk_0 chunk_64 chunk_128 chunk_192 chunk_256 chunk_320 chunk_384 from Erdos1052Z11NearSophieCofactorGridPage0
open private chunk_448 chunk_512 chunk_576 chunk_640 chunk_704 chunk_768 chunk_832 from Erdos1052Z11NearSophieCofactorGridPage1
open private chunk_896 chunk_960 chunk_1024 chunk_1088 chunk_1152 chunk_1216 chunk_1280 from Erdos1052Z11NearSophieCofactorGridPage2
open private chunk_1344 chunk_1408 chunk_1472 chunk_1536 chunk_1600 chunk_1664 chunk_1728 from Erdos1052Z11NearSophieCofactorGridPage3
open private chunk_1792 chunk_1856 chunk_1920 chunk_1984 chunk_2048 chunk_2112 from Erdos1052Z11NearSophieCofactorGridPage4

private theorem full_chunks (q : ℕ) (hq : q < 33) : checkChunk (64 * q) 64 = true := by
  interval_cases q
  · exact chunk_0
  · exact chunk_64
  · exact chunk_128
  · exact chunk_192
  · exact chunk_256
  · exact chunk_320
  · exact chunk_384
  · exact chunk_448
  · exact chunk_512
  · exact chunk_576
  · exact chunk_640
  · exact chunk_704
  · exact chunk_768
  · exact chunk_832
  · exact chunk_896
  · exact chunk_960
  · exact chunk_1024
  · exact chunk_1088
  · exact chunk_1152
  · exact chunk_1216
  · exact chunk_1280
  · exact chunk_1344
  · exact chunk_1408
  · exact chunk_1472
  · exact chunk_1536
  · exact chunk_1600
  · exact chunk_1664
  · exact chunk_1728
  · exact chunk_1792
  · exact chunk_1856
  · exact chunk_1920
  · exact chunk_1984
  · exact chunk_2048

private theorem checked_at_index {i : ℕ} (hi : i < 2172) : validAtIndex i = true := by
  let q := i / 64
  let r := i % 64
  have hq : q ≤ 33 := by dsimp only [q]; omega
  have hr : r < 64 := Nat.mod_lt _ (by decide)
  have hSplit : 64 * q + r = i :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div i 64)
  by_cases hLast : q = 33
  · have hTail : r < 60 := by omega
    have hRow := check_chunk_at chunk_2112 hTail
    rwa [show 2112 + r = i by omega] at hRow
  · have hRow := check_chunk_at (full_chunks q (lt_of_le_of_ne hq hLast)) hr
    rwa [hSplit] at hRow

/-- These residues leave room for every permitted correction on the exponent grid. -/
theorem sophie_factor_residues_eleven_grid_853 {s j : ℕ} (hsLo : 2850 ≤ s) (hsHi : s < 7195)
    (hsOdd : Odd s) (hjLo : 1 ≤ j) (hjHi : j ≤ 104) :
    let rMinus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % 11 ^ (8 * j)
    let rPlus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % 11 ^ (8 * j)
    rMinus + 5 * 11 ^ (8 * (j - 1)) < 11 ^ (8 * j) ∧
      rPlus + 5 * 11 ^ (8 * (j - 1)) < 11 ^ (8 * j) := by
  obtain ⟨z, hz⟩ := hsOdd
  let i := z - 1425
  have hi : i < 2172 := by
    dsimp only [i]
    omega
  have hsEq : s = 2851 + 2 * i := by
    dsimp only [i]
    omega
  rw [hsEq]
  obtain ⟨hMinus, hPlus⟩ := Bool.and_eq_true_iff.mp (checked_at_index hi)
  exact ⟨residue_of_check hMinus hjLo hjHi, residue_of_check hPlus hjLo hjHi⟩

/-- A positive permitted correction cannot make either Sophie factor divisible by the grid modulus. -/
theorem sophie_factors_add_not_dvd_eleven_grid_853 {s j c : ℕ} (hsLo : 2850 ≤ s) (hsHi : s < 7195)
    (hsOdd : Odd s) (hjLo : 1 ≤ j) (hjHi : j ≤ 104) (hcPos : 0 < c)
    (hcBound : c ≤ 5 * 11 ^ (8 * (j - 1))) :
    (¬ 11 ^ (8 * j) ∣ (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) + c) ∧
      (¬ 11 ^ (8 * j) ∣ (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) + c) := by
  have not_dvd_of_residue {F : ℕ}
      (hGap : F % 11 ^ (8 * j) + 5 * 11 ^ (8 * (j - 1)) < 11 ^ (8 * j)) :
      ¬ 11 ^ (8 * j) ∣ F + c := by
    intro hd
    have hSum : F % 11 ^ (8 * j) + c < 11 ^ (8 * j) :=
      (Nat.add_le_add_left hcBound _).trans_lt hGap
    have hcMod : c % 11 ^ (8 * j) = c := Nat.mod_eq_of_lt ((Nat.le_add_left c _).trans_lt hSum)
    have hZero := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [Nat.add_mod, hcMod, Nat.mod_eq_of_lt hSum] at hZero
    exact (hcPos.trans_le (Nat.le_add_left c _)).ne' hZero
  obtain ⟨hMinus, hPlus⟩ := sophie_factor_residues_eleven_grid_853 hsLo hsHi hsOdd hjLo hjHi
  exact ⟨not_dvd_of_residue hMinus, not_dvd_of_residue hPlus⟩

end OMA.Erdos1052Z11NearSophieCofactorGrid
