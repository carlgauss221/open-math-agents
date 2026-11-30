import Erdos1052Z11SophieBinaryCofactorResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieBinaryCofactorResidues4425

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4500

open private blockBase digitsGood residue_of_check from Erdos1052Z11SophieBinaryCofactorResidues

private def validAtIndex (i : ℕ) : Bool :=
  let s := 2503 + 2 * i
  let minus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % blockBase ^ 100
  let plus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % blockBase ^ 100
  digitsGood 100 minus && digitsGood 100 plus

private def checkChunk (start count : ℕ) : Bool :=
  (List.range count).all fun i => validAtIndex (start + i)

private theorem check_chunk_at {start count i : ℕ} (h : checkChunk start count = true)
    (hi : i < count) : validAtIndex (start + i) = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem chunk_0 : checkChunk 0 64 = true := by
  decide +kernel

private theorem chunk_64 : checkChunk 64 64 = true := by
  decide +kernel

private theorem chunk_128 : checkChunk 128 64 = true := by
  decide +kernel

private theorem chunk_192 : checkChunk 192 64 = true := by
  decide +kernel

private theorem chunk_256 : checkChunk 256 64 = true := by
  decide +kernel

private theorem chunk_320 : checkChunk 320 64 = true := by
  decide +kernel

private theorem chunk_384 : checkChunk 384 64 = true := by
  decide +kernel

private theorem chunk_448 : checkChunk 448 64 = true := by
  decide +kernel

private theorem chunk_512 : checkChunk 512 64 = true := by
  decide +kernel

private theorem chunk_576 : checkChunk 576 64 = true := by
  decide +kernel

private theorem chunk_640 : checkChunk 640 64 = true := by
  decide +kernel

private theorem chunk_704 : checkChunk 704 64 = true := by
  decide +kernel

private theorem chunk_768 : checkChunk 768 64 = true := by
  decide +kernel

private theorem chunk_832 : checkChunk 832 64 = true := by
  decide +kernel

private theorem chunk_896 : checkChunk 896 64 = true := by
  decide +kernel

private theorem chunk_960 : checkChunk 960 1 = true := by
  decide +kernel

private theorem full_chunks (q : ℕ) (hq : q < 15) : checkChunk (64 * q) 64 = true := by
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

private theorem checked_at_index {i : ℕ} (hi : i < 961) : validAtIndex i = true := by
  let q := i / 64
  let r := i % 64
  have hq : q ≤ 15 := by dsimp only [q]; omega
  have hr : r < 64 := Nat.mod_lt _ (by decide)
  have hSplit : 64 * q + r = i :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div i 64)
  by_cases hLast : q = 15
  · have hTail : r < 1 := by omega
    have hRow := check_chunk_at chunk_960 hTail
    rwa [show 960 + r = i by omega] at hRow
  · have hRow := check_chunk_at (full_chunks q (lt_of_le_of_ne hq hLast)) hr
    rwa [hSplit] at hRow

/-- These residues leave room for every permitted correction on the exponent grid. -/
theorem sophie_factor_residues_eleven_grid_to4425 {s j : ℕ} (hsLo : 2503 ≤ s) (hsHi : s < 4425)
    (hsOdd : Odd s) (hjLo : 1 ≤ j) (hjHi : j ≤ 100) :
    let rMinus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % 11 ^ (8 * j)
    let rPlus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % 11 ^ (8 * j)
    rMinus + 5 * 11 ^ (8 * (j - 1)) < 11 ^ (8 * j) ∧
      rPlus + 5 * 11 ^ (8 * (j - 1)) < 11 ^ (8 * j) := by
  obtain ⟨z, hz⟩ := hsOdd
  let i := z - 1251
  have hi : i < 961 := by
    dsimp only [i]
    omega
  have hsEq : s = 2503 + 2 * i := by
    dsimp only [i]
    omega
  rw [hsEq]
  obtain ⟨hMinus, hPlus⟩ := Bool.and_eq_true_iff.mp (checked_at_index hi)
  exact ⟨residue_of_check hMinus hjLo hjHi, residue_of_check hPlus hjLo hjHi⟩

/-- A positive permitted correction cannot make either Sophie factor divisible by the grid modulus. -/
theorem sophie_factors_add_not_dvd_eleven_grid_to4425 {s j c : ℕ} (hsLo : 2503 ≤ s) (hsHi : s < 4425)
    (hsOdd : Odd s) (hjLo : 1 ≤ j) (hjHi : j ≤ 100) (hcPos : 0 < c)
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
  obtain ⟨hMinus, hPlus⟩ := sophie_factor_residues_eleven_grid_to4425 hsLo hsHi hsOdd hjLo hjHi
  exact ⟨not_dvd_of_residue hMinus, not_dvd_of_residue hPlus⟩

end OMA.Erdos1052Z11SophieBinaryCofactorResidues4425
