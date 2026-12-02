import Erdos1052Z11ElevenCofactorCorrection
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenCofactorResidueBounds

open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 30000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 4100

private def elevenResidue (m e : ℕ) : ℕ :=
  (1 + squarePower (122 * m) 11 15 e) % (122 * m) / 122

private theorem eleven_residue_eq (m e : ℕ) (he : e < 2 ^ 15) :
    elevenResidue m e = ((1 + 11 ^ e) / 122) % m := by
  unfold elevenResidue
  rw [← Nat.mod_mul_right_div_self]
  exact congrArg (fun x : ℕ => x / 122) ((squarePower_modEq (122 * m) 11 15 e he).add_left 1)

private def wideColumn (i : ℕ) : Bool :=
  decide (elevenResidue (2 ^ 4008) (4 * i + 2) +
    elevenCofactorCorrection (10 ^ 503) < 2 ^ 4008)

private def narrowColumn (i : ℕ) : Bool :=
  let z := elevenResidue (2 ^ 3200) (4 * i + 2)
  (List.range 6).all fun j => decide
    (z % 2 ^ (2450 + 150 * j) + elevenCofactorCorrection (10 ^ (45 * j)) <
      2 ^ (2450 + 150 * j))

private theorem column_at {f : ℕ → Bool} {a c i : ℕ}
    (h : (List.range' a c).all f = true) (ha : a ≤ i) (hc : i < a + c) :
    f i = true := List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨ha, hc⟩)

private theorem wide_00 : (List.range' 0 256).all wideColumn = true := by
  decide +kernel

private theorem wide_01 : (List.range' 256 256).all wideColumn = true := by
  decide +kernel

private theorem wide_02 : (List.range' 512 256).all wideColumn = true := by
  decide +kernel

private theorem wide_03 : (List.range' 768 256).all wideColumn = true := by
  decide +kernel

private theorem wide_04 : (List.range' 1024 256).all wideColumn = true := by
  decide +kernel

private theorem wide_05 : (List.range' 1280 256).all wideColumn = true := by
  decide +kernel

private theorem wide_06 : (List.range' 1536 256).all wideColumn = true := by
  decide +kernel

private theorem wide_07 : (List.range' 1792 256).all wideColumn = true := by
  decide +kernel

private theorem wide_08 : (List.range' 2048 256).all wideColumn = true := by
  decide +kernel

private theorem wide_09 : (List.range' 2304 256).all wideColumn = true := by
  decide +kernel

private theorem wide_10 : (List.range' 2560 256).all wideColumn = true := by
  decide +kernel

private theorem wide_11 : (List.range' 2816 256).all wideColumn = true := by
  decide +kernel

private theorem wide_12 : (List.range' 3072 256).all wideColumn = true := by
  decide +kernel

private theorem wide_13 : (List.range' 3328 256).all wideColumn = true := by
  decide +kernel

private theorem wide_14 : (List.range' 3584 256).all wideColumn = true := by
  decide +kernel

private theorem wide_15 : (List.range' 3840 256).all wideColumn = true := by
  decide +kernel

private theorem wide_16 : (List.range' 4096 256).all wideColumn = true := by
  decide +kernel

private theorem wide_17 : (List.range' 4352 256).all wideColumn = true := by
  decide +kernel

private theorem wide_18 : (List.range' 4608 256).all wideColumn = true := by
  decide +kernel

private theorem wide_19 : (List.range' 4864 256).all wideColumn = true := by
  decide +kernel

private theorem wide_20 : (List.range' 5120 256).all wideColumn = true := by
  decide +kernel

private theorem wide_21 : (List.range' 5376 256).all wideColumn = true := by
  decide +kernel

private theorem wide_22 : (List.range' 5632 256).all wideColumn = true := by
  decide +kernel

private theorem wide_23 : (List.range' 5888 160).all wideColumn = true := by
  decide +kernel

private theorem wide_checked {i : ℕ} (hi : i < 6048) : wideColumn i = true := by
  have hPage : i / 256 < 24 := by omega
  interval_cases h : i / 256

  · exact column_at wide_00 (by omega) (by omega)

  · exact column_at wide_01 (by omega) (by omega)

  · exact column_at wide_02 (by omega) (by omega)

  · exact column_at wide_03 (by omega) (by omega)

  · exact column_at wide_04 (by omega) (by omega)

  · exact column_at wide_05 (by omega) (by omega)

  · exact column_at wide_06 (by omega) (by omega)

  · exact column_at wide_07 (by omega) (by omega)

  · exact column_at wide_08 (by omega) (by omega)

  · exact column_at wide_09 (by omega) (by omega)

  · exact column_at wide_10 (by omega) (by omega)

  · exact column_at wide_11 (by omega) (by omega)

  · exact column_at wide_12 (by omega) (by omega)

  · exact column_at wide_13 (by omega) (by omega)

  · exact column_at wide_14 (by omega) (by omega)

  · exact column_at wide_15 (by omega) (by omega)

  · exact column_at wide_16 (by omega) (by omega)

  · exact column_at wide_17 (by omega) (by omega)

  · exact column_at wide_18 (by omega) (by omega)

  · exact column_at wide_19 (by omega) (by omega)

  · exact column_at wide_20 (by omega) (by omega)

  · exact column_at wide_21 (by omega) (by omega)

  · exact column_at wide_22 (by omega) (by omega)

  · exact column_at wide_23 (by omega) (by omega)

private theorem narrow_00 : (List.range' 0 128).all narrowColumn = true := by
  decide +kernel

private theorem narrow_01 : (List.range' 128 128).all narrowColumn = true := by
  decide +kernel

private theorem narrow_02 : (List.range' 256 128).all narrowColumn = true := by
  decide +kernel

private theorem narrow_03 : (List.range' 384 128).all narrowColumn = true := by
  decide +kernel

private theorem narrow_04 : (List.range' 512 128).all narrowColumn = true := by
  decide +kernel

private theorem narrow_05 : (List.range' 640 106).all narrowColumn = true := by
  decide +kernel

private theorem narrow_checked {i : ℕ} (hi : i < 746) : narrowColumn i = true := by
  have hPage : i / 128 < 6 := by omega
  interval_cases h : i / 128

  · exact column_at narrow_00 (by omega) (by omega)

  · exact column_at narrow_01 (by omega) (by omega)

  · exact column_at narrow_02 (by omega) (by omega)

  · exact column_at narrow_03 (by omega) (by omega)

  · exact column_at narrow_04 (by omega) (by omega)

  · exact column_at narrow_05 (by omega) (by omega)

/-- The broad exponent window has room below the next binary multiple for
every possible positive correction. -/
theorem eleven_seed_residue_lt_of_le_24190 {e : ℕ} (he : e ≤ 24190) (he4 : e % 4 = 2) :
    ((1 + 11 ^ e) / 122) % 2 ^ 4008 + elevenCofactorCorrection (10 ^ 503) < 2 ^ 4008 := by
  have h := of_decide_eq_true (wide_checked (i := e / 4) (by omega))
  change elevenResidue (2 ^ 4008) (4 * (e / 4) + 2) + elevenCofactorCorrection (10 ^ 503) <
    2 ^ 4008 at h
  rw [show 4 * (e / 4) + 2 = e by omega, eleven_residue_eq _ _ (by omega)] at h
  exact h

/-- For the smaller eleven window, each of the six possible small support
counts admits a correspondingly smaller binary modulus. -/
theorem eleven_seed_residue_lt_of_le_2982 {e j : ℕ}
    (he : e ≤ 2982) (he4 : e % 4 = 2) (hj : j ≤ 5) :
    ((1 + 11 ^ e) / 122) % 2 ^ (2450 + 150 * j) +
      elevenCofactorCorrection (10 ^ (45 * j)) < 2 ^ (2450 + 150 * j) := by
  have h := List.all_eq_true.mp (narrow_checked (i := e / 4) (by omega)) j
    (List.mem_range.mpr (by omega : j < 6))
  have hLT := of_decide_eq_true h
  change (elevenResidue (2 ^ 3200) (4 * (e / 4) + 2)) % 2 ^ (2450 + 150 * j) +
    elevenCofactorCorrection (10 ^ (45 * j)) < 2 ^ (2450 + 150 * j) at hLT
  rw [show 4 * (e / 4) + 2 = e by omega, eleven_residue_eq _ _ (by omega),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 2450 + 150 * j ≤ 3200))] at hLT
  exact hLT

#print axioms eleven_seed_residue_lt_of_le_24190
#print axioms eleven_seed_residue_lt_of_le_2982

end OMA.Erdos1052Z11ElevenCofactorResidueBounds
