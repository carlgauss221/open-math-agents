import Erdos1052Z11SophieBinaryCofactorResidues
import Erdos1052Z11FarBinaryHalfIndexExtraSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LowSophieBinaryCofactorResidues

open OMA.Erdos1052Z11FarBinaryHalfIndexExtraSieve (furtherBinarySurvivors)
open private blockBase digitsGood digit_of_check residue_of_digit
  from Erdos1052Z11SophieBinaryCofactorResidues

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 5000

private def lowGridRow (s : ℕ) : Bool :=
  let minus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % blockBase ^ 77
  let plus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % blockBase ^ 77
  digitsGood 77 minus && digitsGood 77 plus

private def lowBinaryChunk0 : List ℕ :=
  [2557, 2591, 2657, 2659, 2693, 2797, 2897, 2971, 3011, 3041]

private def lowBinaryChunk1 : List ℕ :=
  [3083, 3217, 3251, 3373, 3389, 3533, 3613, 3677, 3733, 3761]

private def lowBinaryChunk2 : List ℕ :=
  [3823, 3917, 3989, 4019, 4021, 4093, 4153, 4243, 4339]

private def lowBinaryIndices : List ℕ :=
  lowBinaryChunk0 ++ lowBinaryChunk1 ++ lowBinaryChunk2

private theorem low_binary_indices_exact : furtherBinarySurvivors = lowBinaryIndices.toFinset := by
  decide +kernel

private theorem low_chunk0_checked : lowBinaryChunk0.all lowGridRow = true := by
  decide +kernel

private theorem low_chunk1_checked : lowBinaryChunk1.all lowGridRow = true := by
  decide +kernel

private theorem low_chunk2_checked : lowBinaryChunk2.all lowGridRow = true := by
  decide +kernel

private theorem low_binary_checked {s : ℕ} (hs : s ∈ furtherBinarySurvivors) :
    lowGridRow s = true := by
  have hAll : lowBinaryIndices.all lowGridRow = true := by
    simp only [lowBinaryIndices, List.all_append, low_chunk0_checked, low_chunk1_checked,
      low_chunk2_checked, Bool.and_self]
  rw [low_binary_indices_exact, List.mem_toFinset] at hs
  exact List.all_eq_true.mp hAll s hs

private theorem low_residue_of_check {F j : ℕ} (h : digitsGood 77 (F % blockBase ^ 77) = true)
    (hjLo : 1 ≤ j) (hjHi : j ≤ 77) :
    F % 11 ^ (8 * j) + 5 * 11 ^ (8 * (j - 1)) < 11 ^ (8 * j) := by
  have hRow := residue_of_digit (digit_of_check h (show j - 1 < 77 by omega))
  rw [Nat.sub_add_cancel hjLo, Nat.mod_mod_of_dvd F (pow_dvd_pow blockBase hjHi)] at hRow
  simpa only [blockBase, ← pow_mul] using hRow

/-- The low surviving binary indices leave room for the whole correction interval. -/
theorem sophie_factor_residues_eleven_grid_low {s j : ℕ} (hs : s ∈ furtherBinarySurvivors)
    (hjLo : 1 ≤ j) (hjHi : j ≤ 77) :
    let rMinus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % 11 ^ (8 * j)
    let rPlus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % 11 ^ (8 * j)
    rMinus + 5 * 11 ^ (8 * (j - 1)) < 11 ^ (8 * j) ∧
      rPlus + 5 * 11 ^ (8 * (j - 1)) < 11 ^ (8 * j) := by
  obtain ⟨hMinus, hPlus⟩ := Bool.and_eq_true_iff.mp (low_binary_checked hs)
  exact ⟨low_residue_of_check hMinus hjLo hjHi, low_residue_of_check hPlus hjLo hjHi⟩

/-- No positive correction in the stated range makes either factor divisible by the modulus. -/
theorem sophie_factors_add_not_dvd_eleven_grid_low {s j c : ℕ} (hs : s ∈ furtherBinarySurvivors)
    (hjLo : 1 ≤ j) (hjHi : j ≤ 77) (hcPos : 0 < c)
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
  obtain ⟨hMinus, hPlus⟩ := sophie_factor_residues_eleven_grid_low hs hjLo hjHi
  exact ⟨not_dvd_of_residue hMinus, not_dvd_of_residue hPlus⟩

end OMA.Erdos1052Z11LowSophieBinaryCofactorResidues
