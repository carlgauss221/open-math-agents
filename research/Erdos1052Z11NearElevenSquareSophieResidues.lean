import Mathlib

namespace OMA.Erdos1052Z11NearElevenSquareSophieResidues

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 7000

private def validAtIndex (i : ℕ) : Bool :=
  let s := 2503 + 2 * i
  let rMinus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % 11 ^ 329
  let rPlus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % 11 ^ 329
  decide ((0 < rMinus ∧ rMinus + 5 * 10 ^ 337 < 11 ^ 329) ∧
    (0 < rPlus ∧ rPlus + 5 * 10 ^ 337 < 11 ^ 329))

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

private theorem chunk_2048 : checkChunk 2048 76 = true := by
  decide +kernel

private theorem full_chunks (q : ℕ) (hq : q < 16) : checkChunk (128 * q) 128 = true := by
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

private theorem checked_at_index {i : ℕ} (hi : i < 2124) : validAtIndex i = true := by
  let q := i / 128
  let r := i % 128
  have hq : q ≤ 16 := by dsimp only [q]; omega
  have hr : r < 128 := Nat.mod_lt _ (by decide)
  have hSplit : 128 * q + r = i :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div i 128)
  by_cases hLast : q = 16
  · have hTail : r < 76 := by omega
    have hRow := check_chunk_at chunk_2048 hTail
    rwa [show 2048 + r = i by omega] at hRow
  · have hRow := check_chunk_at (full_chunks q (lt_of_le_of_ne hq hLast)) hr
    rwa [hSplit] at hRow

/-- Both Sophie factors have nonzero residues with room for the bounded correction. -/
private theorem sophie_residues_between {s : ℕ} (hsLo : 2503 ≤ s) (hsHi : s < 6750) (hsOdd : Odd s) :
    let rMinus := (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) % 11 ^ 329
    let rPlus := (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) % 11 ^ 329
    (0 < rMinus ∧ rMinus + 5 * 10 ^ 337 < 11 ^ 329) ∧
      (0 < rPlus ∧ rPlus + 5 * 10 ^ 337 < 11 ^ 329) := by
  obtain ⟨j, hj⟩ := hsOdd
  let i := j - 1251
  have hi : i < 2124 := by
    dsimp only [i]
    omega
  have hsEq : s = 2503 + 2 * i := by
    dsimp only [i]
    omega
  rw [hsEq]
  exact of_decide_eq_true (checked_at_index hi)

private theorem successor_le_328_of_residue {F p d : ℕ}
    (hd : d ≤ 5 * 10 ^ 337) (hFactor : F = p * d)
    (hPos : 0 < F % 11 ^ 329) (hGap : F % 11 ^ 329 + 5 * 10 ^ 337 < 11 ^ 329) :
    padicValNat 11 (p + 1) ≤ 328 := by
  by_contra! hBig
  have hDvd : (11 : ℕ) ^ 329 ∣ p + 1 :=
    (Nat.pow_dvd_pow 11 (show 329 ≤ padicValNat 11 (p + 1) from hBig)).trans pow_padicValNat_dvd
  have hRaw : (11 : ℕ) ^ 329 ∣ (p + 1) * d := dvd_mul_of_dvd_left hDvd d
  rw [Nat.add_mul, Nat.one_mul, ← hFactor] at hRaw
  have hSum : F % 11 ^ 329 + d < 11 ^ 329 :=
    (Nat.add_le_add_left hd _).trans_lt hGap
  have hdMod : d % 11 ^ 329 = d := Nat.mod_eq_of_lt ((Nat.le_add_left d _).trans_lt hSum)
  have hZero := Nat.dvd_iff_mod_eq_zero.mp hRaw
  rw [Nat.add_mod, hdMod, Nat.mod_eq_of_lt hSum] at hZero
  exact (hPos.trans_le (Nat.le_add_right _ d)).ne' hZero

/-- The finite Sophie residue check bounds the two binary-block successor valuations. -/
theorem sophie_successors_le_328_at_6750 {s u v D E : ℕ}
    (hsLo : 2503 ≤ s) (hsHi : s < 6750) (hsOdd : Odd s)
    (hD : D ≤ 5 * 10 ^ 337) (hE : E ≤ 5 * 10 ^ 337)
    (hu : 2 ^ s + 1 - 2 ^ ((s + 1) / 2) = u * D)
    (hv : 2 ^ s + 1 + 2 ^ ((s + 1) / 2) = v * E) :
    padicValNat 11 (u + 1) ≤ 328 ∧ padicValNat 11 (v + 1) ≤ 328 := by
  obtain ⟨⟨hMinusPos, hMinusGap⟩, ⟨hPlusPos, hPlusGap⟩⟩ :=
    sophie_residues_between hsLo hsHi hsOdd
  exact ⟨successor_le_328_of_residue hD hu hMinusPos hMinusGap,
    successor_le_328_of_residue hE hv hPlusPos hPlusGap⟩

end OMA.Erdos1052Z11NearElevenSquareSophieResidues
