import Mathlib

namespace OMA.Erdos1052Z11SophieBinaryElevenResidues

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4000

private def validAtIndex (i : ℕ) : Bool :=
  let s := 2503 + 2 * i
  let rMinus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % 11 ^ 234
  let rPlus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % 11 ^ 234
  decide ((0 < rMinus ∧ rMinus + 40 * 10 ^ 239 < 11 ^ 234) ∧
    (0 < rPlus ∧ rPlus + 40 * 10 ^ 239 < 11 ^ 234))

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

private theorem chunk_640 : checkChunk 640 7 = true := by
  decide +kernel

private theorem checked_at_index {i : ℕ} (hi : i < 647) : validAtIndex i = true := by
  by_cases h0 : i < 64
  · simpa only [zero_add] using check_chunk_at chunk_0 h0
  by_cases h64 : i < 128
  · have hRow := check_chunk_at (i := i - 64) chunk_64 (by omega)
    rwa [show 64 + (i - 64) = i by omega] at hRow
  by_cases h128 : i < 192
  · have hRow := check_chunk_at (i := i - 128) chunk_128 (by omega)
    rwa [show 128 + (i - 128) = i by omega] at hRow
  by_cases h192 : i < 256
  · have hRow := check_chunk_at (i := i - 192) chunk_192 (by omega)
    rwa [show 192 + (i - 192) = i by omega] at hRow
  by_cases h256 : i < 320
  · have hRow := check_chunk_at (i := i - 256) chunk_256 (by omega)
    rwa [show 256 + (i - 256) = i by omega] at hRow
  by_cases h320 : i < 384
  · have hRow := check_chunk_at (i := i - 320) chunk_320 (by omega)
    rwa [show 320 + (i - 320) = i by omega] at hRow
  by_cases h384 : i < 448
  · have hRow := check_chunk_at (i := i - 384) chunk_384 (by omega)
    rwa [show 384 + (i - 384) = i by omega] at hRow
  by_cases h448 : i < 512
  · have hRow := check_chunk_at (i := i - 448) chunk_448 (by omega)
    rwa [show 448 + (i - 448) = i by omega] at hRow
  by_cases h512 : i < 576
  · have hRow := check_chunk_at (i := i - 512) chunk_512 (by omega)
    rwa [show 512 + (i - 512) = i by omega] at hRow
  by_cases h576 : i < 640
  · have hRow := check_chunk_at (i := i - 576) chunk_576 (by omega)
    rwa [show 576 + (i - 576) = i by omega] at hRow
  have hRow := check_chunk_at (i := i - 640) chunk_640 (by omega)
  rwa [show 640 + (i - 640) = i by omega] at hRow


/-- Both Sophie factors have nonzero residues with room for the bounded correction. -/
theorem sophie_residues_between {s : ℕ} (hsLo : 2503 ≤ s) (hsHi : s < 3797) (hsOdd : Odd s) :
    let rMinus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % 11 ^ 234
    let rPlus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % 11 ^ 234
    (0 < rMinus ∧ rMinus + 40 * 10 ^ 239 < 11 ^ 234) ∧
      (0 < rPlus ∧ rPlus + 40 * 10 ^ 239 < 11 ^ 234) := by
  obtain ⟨j, hj⟩ := hsOdd
  let i := j - 1251
  have hi : i < 647 := by
    dsimp only [i]
    omega
  have hsEq : s = 2503 + 2 * i := by
    dsimp only [i]
    omega
  rw [hsEq]
  exact of_decide_eq_true (checked_at_index hi)

/-- A correction in the specified range leaves both factors nonzero modulo the power of eleven. -/
theorem sophie_factors_add_not_dvd_eleven {s c : ℕ} (hsLo : 2503 ≤ s) (hsHi : s < 3797)
    (hsOdd : Odd s) (hc : c ≤ 40 * 10 ^ 239) :
    (¬ 11 ^ 234 ∣ (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) + c) ∧
      (¬ 11 ^ 234 ∣ (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) + c) := by
  have not_dvd_of_residue {F : ℕ} (hPos : 0 < F % 11 ^ 234)
      (hGap : F % 11 ^ 234 + 40 * 10 ^ 239 < 11 ^ 234) : ¬ 11 ^ 234 ∣ F + c := by
    intro hd
    have hSum : F % 11 ^ 234 + c < 11 ^ 234 :=
      (Nat.add_le_add_left hc _).trans_lt hGap
    have hcMod : c % 11 ^ 234 = c := Nat.mod_eq_of_lt ((Nat.le_add_left c _).trans_lt hSum)
    have hZero := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [Nat.add_mod, hcMod, Nat.mod_eq_of_lt hSum] at hZero
    exact (hPos.trans_le (Nat.le_add_right _ c)).ne' hZero
  obtain ⟨⟨hMinusPos, hMinusGap⟩, ⟨hPlusPos, hPlusGap⟩⟩ :=
    sophie_residues_between hsLo hsHi hsOdd
  exact ⟨not_dvd_of_residue hMinusPos hMinusGap, not_dvd_of_residue hPlusPos hPlusGap⟩

end OMA.Erdos1052Z11SophieBinaryElevenResidues
