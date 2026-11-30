import Mathlib

namespace OMA.Erdos1052Z11SophieBinaryElevenResidues14925

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 15000

private def validAtIndex (i : ℕ) : Bool :=
  let s := 7101 + 2 * i
  let rMinus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % 11 ^ 790
  let rPlus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % 11 ^ 790
  decide ((0 < rMinus ∧ rMinus + 5 * 10 ^ 806 < 11 ^ 790) ∧
    (0 < rPlus ∧ rPlus + 5 * 10 ^ 806 < 11 ^ 790))

private def checkChunk (start count : ℕ) : Bool :=
  (List.range count).all fun i => validAtIndex (start + i)

private theorem check_chunk_at {start count i : ℕ} (h : checkChunk start count = true)
    (hi : i < count) : validAtIndex (start + i) = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem chunk_0 : checkChunk 0 128 = true := by
  decide +kernel

private theorem chunk_128 : checkChunk 128 128 = true := by
  decide +kernel

private theorem chunk_256 : checkChunk 256 128 = true := by
  decide +kernel

private theorem chunk_384 : checkChunk 384 128 = true := by
  decide +kernel

private theorem chunk_512 : checkChunk 512 128 = true := by
  decide +kernel

private theorem chunk_640 : checkChunk 640 128 = true := by
  decide +kernel

private theorem chunk_768 : checkChunk 768 128 = true := by
  decide +kernel

private theorem chunk_896 : checkChunk 896 128 = true := by
  decide +kernel

private theorem chunk_1024 : checkChunk 1024 128 = true := by
  decide +kernel

private theorem chunk_1152 : checkChunk 1152 128 = true := by
  decide +kernel

private theorem chunk_1280 : checkChunk 1280 128 = true := by
  decide +kernel

private theorem chunk_1408 : checkChunk 1408 128 = true := by
  decide +kernel

private theorem chunk_1536 : checkChunk 1536 128 = true := by
  decide +kernel

private theorem chunk_1664 : checkChunk 1664 128 = true := by
  decide +kernel

private theorem chunk_1792 : checkChunk 1792 128 = true := by
  decide +kernel

private theorem chunk_1920 : checkChunk 1920 128 = true := by
  decide +kernel

private theorem chunk_2048 : checkChunk 2048 128 = true := by
  decide +kernel

private theorem chunk_2176 : checkChunk 2176 128 = true := by
  decide +kernel

private theorem chunk_2304 : checkChunk 2304 128 = true := by
  decide +kernel

private theorem chunk_2432 : checkChunk 2432 128 = true := by
  decide +kernel

private theorem chunk_2560 : checkChunk 2560 128 = true := by
  decide +kernel

private theorem chunk_2688 : checkChunk 2688 128 = true := by
  decide +kernel

private theorem chunk_2816 : checkChunk 2816 128 = true := by
  decide +kernel

private theorem chunk_2944 : checkChunk 2944 128 = true := by
  decide +kernel

private theorem chunk_3072 : checkChunk 3072 128 = true := by
  decide +kernel

private theorem chunk_3200 : checkChunk 3200 128 = true := by
  decide +kernel

private theorem chunk_3328 : checkChunk 3328 128 = true := by
  decide +kernel

private theorem chunk_3456 : checkChunk 3456 128 = true := by
  decide +kernel

private theorem chunk_3584 : checkChunk 3584 128 = true := by
  decide +kernel

private theorem chunk_3712 : checkChunk 3712 128 = true := by
  decide +kernel

private theorem chunk_3840 : checkChunk 3840 72 = true := by
  decide +kernel

private theorem full_chunks (q : ℕ) (hq : q < 30) : checkChunk (128 * q) 128 = true := by
  interval_cases q
  · exact chunk_0
  · exact chunk_128
  · exact chunk_256
  · exact chunk_384
  · exact chunk_512
  · exact chunk_640
  · exact chunk_768
  · exact chunk_896
  · exact chunk_1024
  · exact chunk_1152
  · exact chunk_1280
  · exact chunk_1408
  · exact chunk_1536
  · exact chunk_1664
  · exact chunk_1792
  · exact chunk_1920
  · exact chunk_2048
  · exact chunk_2176
  · exact chunk_2304
  · exact chunk_2432
  · exact chunk_2560
  · exact chunk_2688
  · exact chunk_2816
  · exact chunk_2944
  · exact chunk_3072
  · exact chunk_3200
  · exact chunk_3328
  · exact chunk_3456
  · exact chunk_3584
  · exact chunk_3712

private theorem checked_at_index {i : ℕ} (hi : i < 3912) : validAtIndex i = true := by
  let q := i / 128
  let r := i % 128
  have hq : q ≤ 30 := by dsimp only [q]; omega
  have hr : r < 128 := Nat.mod_lt _ (by decide)
  have hSplit : 128 * q + r = i :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div i 128)
  by_cases hLast : q = 30
  · have hTail : r < 72 := by omega
    have hRow := check_chunk_at chunk_3840 hTail
    rwa [show 3840 + r = i by omega] at hRow
  · have hRow := check_chunk_at (full_chunks q (lt_of_le_of_ne hq hLast)) hr
    rwa [hSplit] at hRow

/-- Both Sophie factors have nonzero residues with room for the bounded correction. -/
theorem sophie_residues_between_14925 {s : ℕ} (hsLo : 7100 ≤ s) (hsHi : s < 14925) (hsOdd : Odd s) :
    let rMinus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % 11 ^ 790
    let rPlus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % 11 ^ 790
    (0 < rMinus ∧ rMinus + 5 * 10 ^ 806 < 11 ^ 790) ∧
      (0 < rPlus ∧ rPlus + 5 * 10 ^ 806 < 11 ^ 790) := by
  obtain ⟨j, hj⟩ := hsOdd
  let i := j - 3550
  have hi : i < 3912 := by
    dsimp only [i]
    omega
  have hsEq : s = 7101 + 2 * i := by
    dsimp only [i]
    omega
  rw [hsEq]
  exact of_decide_eq_true (checked_at_index hi)

/-- A correction in the specified range leaves both factors nonzero modulo the power of eleven. -/
theorem sophie_factors_add_not_dvd_eleven_14925 {s c : ℕ} (hsLo : 7100 ≤ s) (hsHi : s < 14925)
    (hsOdd : Odd s) (hc : c ≤ 5 * 10 ^ 806) :
    (¬ 11 ^ 790 ∣ (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) + c) ∧
      (¬ 11 ^ 790 ∣ (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) + c) := by
  have not_dvd_of_residue {F : ℕ} (hPos : 0 < F % 11 ^ 790)
      (hGap : F % 11 ^ 790 + 5 * 10 ^ 806 < 11 ^ 790) : ¬ 11 ^ 790 ∣ F + c := by
    intro hd
    have hSum : F % 11 ^ 790 + c < 11 ^ 790 :=
      (Nat.add_le_add_left hc _).trans_lt hGap
    have hcMod : c % 11 ^ 790 = c := Nat.mod_eq_of_lt ((Nat.le_add_left c _).trans_lt hSum)
    have hZero := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [Nat.add_mod, hcMod, Nat.mod_eq_of_lt hSum] at hZero
    exact (hPos.trans_le (Nat.le_add_right _ c)).ne' hZero
  obtain ⟨⟨hMinusPos, hMinusGap⟩, ⟨hPlusPos, hPlusGap⟩⟩ :=
    sophie_residues_between_14925 hsLo hsHi hsOdd
  exact ⟨not_dvd_of_residue hMinusPos hMinusGap, not_dvd_of_residue hPlusPos hPlusGap⟩

end OMA.Erdos1052Z11SophieBinaryElevenResidues14925
