import Erdos1052Z11SingleNonseedJointResidueChecks

namespace OMA.Erdos1052Z11SingleNonseedJointResidueCases

/-- A terminal residue check persists when the modulus is replaced by a positive multiple. -/
theorem terminal_residue_of_modulus_dvd {Y L M : ℕ}
    (hMPos : 0 < M) (hDvd : L ∣ M) (hResidue : SingleNonseedTerminalResidue Y L) :
    SingleNonseedTerminalResidue Y M := by
  let B := singleNonseedTerminalBound Y M
  let B' := singleNonseedTerminalBound Y L
  obtain ⟨hL, hY, hSize, hRem⟩ := hResidue
  change Y ≤ (L - 4) * B' at hSize
  change Y % L + 4 * B' < L at hRem
  have hLM := Nat.le_of_dvd hMPos hDvd
  have hM : 5 ≤ M := hL.trans hLM
  have hd : 0 < M - 4 := by omega
  have hSizeM : Y ≤ (M - 4) * B := by
    have hDiv := Nat.mod_add_div (Y + M - 5) (M - 4)
    have hSmall := Nat.mod_lt (Y + M - 5) hd
    change (Y + M - 5) % (M - 4) + (M - 4) * B = Y + M - 5 at hDiv
    omega
  have hB : B ≤ B' := by
    have hYUp : Y ≤ B' * (M - 4) := calc
      _ ≤ (L - 4) * B' := hSize
      _ ≤ (M - 4) * B' := Nat.mul_le_mul_right _ (by omega)
      _ = _ := Nat.mul_comm _ _
    apply Nat.le_of_lt_succ
    change (Y + M - 5) / (M - 4) < B' + 1
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨k, hk⟩ := hDvd
  have hLPos : 0 < L := by omega
  have hQuot : Y % M / L < k := (Nat.div_lt_iff_lt_mul hLPos).mpr (by
    rw [Nat.mul_comm, ← hk]
    exact Nat.mod_lt _ hMPos)
  have hTrunc : L * (Y % M / L + 1) ≤ M :=
    (Nat.mul_le_mul_left L (Nat.succ_le_of_lt hQuot)).trans hk.symm.le
  rw [Nat.mul_add, Nat.mul_one] at hTrunc
  have hMod := Nat.mod_add_div (Y % M) L
  rw [Nat.mod_mod_of_dvd _ ⟨k, hk⟩] at hMod
  refine ⟨hM, hY, hSizeM, ?_⟩
  change Y % M + 4 * B < M
  omega

def singleNonseedBandStart (i : ℕ) : ℕ := 2503 + 512 * i

def singleNonseedBandModulus (e i : ℕ) : ℕ :=
  let lower := singleNonseedBandStart i
  let upper := lower + 511
  2 ^ (2 * lower - 1408) * 11 ^ (e - 80 - 350 - 348 - 4 * sophieWeightCap upper)

def jointResidueBandCheck (es : List ℕ) : Bool :=
  es.all fun e => (List.range 6).all fun i =>
    if 2 * singleNonseedBandStart i ≤ 1408 + (singleNonseedBinaryCutoff e - 1) then
      decide (SingleNonseedTerminalResidue (singleNonseedElevenSeed e) (singleNonseedBandModulus e i))
    else true

theorem joint_residue_of_band_check {es : List ℕ} {e s : ℕ}
    (hCheck : jointResidueBandCheck es = true) (he : e ∈ es)
    (hsLo : 2503 ≤ s) (hsHi : s ≤ 5125) (hmHi : 2 * s ≤ 1408 + (singleNonseedBinaryCutoff e - 1)) :
    SingleNonseedTerminalResidue (singleNonseedElevenSeed e) (singleNonseedJointModulus e s) := by
  let i := (s - 2503) / 512
  have hi : i < 6 := by dsimp only [i]; omega
  have hsLower : singleNonseedBandStart i ≤ s := by dsimp only [singleNonseedBandStart, i]; omega
  have hsUpper : s ≤ singleNonseedBandStart i + 511 := by dsimp only [singleNonseedBandStart, i]; omega
  have hGate : 2 * singleNonseedBandStart i ≤ 1408 + (singleNonseedBinaryCutoff e - 1) := by omega
  have hV := List.all_eq_true.mp (List.all_eq_true.mp hCheck e he) i (List.mem_range.mpr hi)
  rw [if_pos hGate] at hV
  have hSmaller := of_decide_eq_true hV
  have hW : sophieWeightCap s ≤ sophieWeightCap (singleNonseedBandStart i + 511) :=
    Nat.div_le_div_right (Nat.mul_le_mul_left 29 hsUpper)
  have hDvd : singleNonseedBandModulus e i ∣ singleNonseedJointModulus e s := by
    unfold singleNonseedBandModulus singleNonseedJointModulus
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 11 (by omega))
  have hPos : 0 < singleNonseedJointModulus e s :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  exact terminal_residue_of_modulus_dvd hPos hDvd hSmaller

#print axioms terminal_residue_of_modulus_dvd

end OMA.Erdos1052Z11SingleNonseedJointResidueCases
