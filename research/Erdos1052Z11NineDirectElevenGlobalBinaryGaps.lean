import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NineDirectElevenGlobalBinaryGaps

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 130000

private def lowerModulus : ℕ := 2 ^ 1710

private def upperModulus : ℕ := 2 ^ 8950

private def lowerMargin : ℕ := 244 * 10 ^ 508

private def upperMargin : ℕ := lowerMargin * 2 ^ 1709 * 11 ^ 1589

private def gapCheck (residue : ℕ) : Bool :=
  decide (lowerMargin < residue % lowerModulus) &&
    decide (residue + upperMargin < upperModulus)

private def gapRun : ℕ → ℕ → Bool
  | 0, _ => true
  | length + 1, residue =>
    gapCheck ((residue + 123) % upperModulus) &&
      gapRun length ((14641 * residue) % upperModulus)

private def gapWindow (start length : ℕ) : Bool :=
  gapRun length ((11 : ℕ) ^ start % upperModulus)

private theorem next_residue (e : ℕ) :
    (14641 * ((11 : ℕ) ^ e % upperModulus)) % upperModulus =
      (11 : ℕ) ^ (e + 4) % upperModulus := by
  have h := Nat.ModEq.mul_left 14641 (Nat.mod_modEq ((11 : ℕ) ^ e) upperModulus)
  rw [Nat.add_comm e 4, pow_add (11 : ℕ) 4 e]
  exact h

private theorem gap_check_of_window {start length i : ℕ}
    (hWindow : gapWindow start length = true) (hi : i < length) :
    gapCheck (((11 : ℕ) ^ (start + 4 * i) + 123) % upperModulus) = true := by
  induction length generalizing start i with
  | zero => omega
  | succ length ih =>
    rw [gapWindow, gapRun] at hWindow
    obtain ⟨hFirst, hTail⟩ := Bool.and_eq_true_iff.mp hWindow
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      have h := (Nat.mod_modEq ((11 : ℕ) ^ start) upperModulus).add_right 123
      change ((((11 : ℕ) ^ start % upperModulus) + 123) % upperModulus) =
        (((11 : ℕ) ^ start + 123) % upperModulus) at h
      rw [← h]
      exact hFirst
    | succ i =>
      rw [next_residue] at hTail
      have hCheck := ih (start := start + 4) (i := i) hTail (by omega)
      rwa [show start + 4 + 4 * i = start + 4 * (i + 1) by omega] at hCheck

private def gapBatch (batch : ℕ) : Bool :=
  (List.range 6).all fun i => gapWindow (13094 + 2048 * (6 * batch + i)) 512

private theorem batch00 : gapBatch 0 = true := by decide +kernel
private theorem batch01 : gapBatch 1 = true := by decide +kernel
private theorem batch02 : gapBatch 2 = true := by decide +kernel
private theorem batch03 : gapBatch 3 = true := by decide +kernel
private theorem batch04 : gapBatch 4 = true := by decide +kernel
private theorem batch05 : gapBatch 5 = true := by decide +kernel
private theorem batch06 : gapBatch 6 = true := by decide +kernel
private theorem batch07 : gapBatch 7 = true := by decide +kernel
private theorem batch08 : gapBatch 8 = true := by decide +kernel
private theorem tail_checked : gapWindow 123686 396 = true := by decide +kernel

private theorem batch_checked {batch : ℕ} (hb : batch < 9) : gapBatch batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 ∨ batch = 4 ∨
      batch = 5 ∨ batch = 6 ∨ batch = 7 ∨ batch = 8 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact batch00
  · exact batch01
  · exact batch02
  · exact batch03
  · exact batch04
  · exact batch05
  · exact batch06
  · exact batch07
  · exact batch08

private theorem complete_window_checked {i : ℕ} (hi : i < 54) :
    gapWindow (13094 + 2048 * i) 512 = true := by
  have hBatch := batch_checked (batch := i / 6) (by omega)
  unfold gapBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 6)
    (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rwa [Nat.div_add_mod] at hWindow

private theorem gap_check_of_exponent {e : ℕ} (heLo : 13094 ≤ e) (heHi : e ≤ 125266)
    (he4 : e % 4 = 2) :
    gapCheck (((11 : ℕ) ^ e + 123) % upperModulus) = true := by
  by_cases hFull : e < 123686
  · let i := (e - 13094) / 4
    have hBlock : i / 512 < 54 := by
      dsimp only [i]
      omega
    have hEq : 13094 + 2048 * (i / 512) + 4 * (i % 512) = e := by
      dsimp only [i]
      omega
    have hCheck := gap_check_of_window (complete_window_checked hBlock)
      (Nat.mod_lt i (by decide : 0 < (512 : ℕ)))
    rwa [hEq] at hCheck
  · let i := (e - 123686) / 4
    have hIndex : i < 396 := by
      dsimp only [i]
      omega
    have hEq : 123686 + 4 * i = e := by
      dsimp only [i]
      omega
    have hCheck := gap_check_of_window tail_checked hIndex
    rwa [hEq] at hCheck

/-- The lower gap for the full exponent range is computed from the
same residues as the upper gap, using divisibility of the moduli. -/
theorem eleven_direct_global_lower_gap {e : ℕ} (heLo : 13094 ≤ e) (heHi : e ≤ 125266)
    (he4 : e % 4 = 2) : 244 * 10 ^ 508 < ((11 : ℕ) ^ e + 123) % 2 ^ 1710 := by
  have hCheck := gap_check_of_exponent heLo heHi he4
  unfold gapCheck at hCheck
  have hLower : lowerMargin < (((11 : ℕ) ^ e + 123) % upperModulus) % lowerModulus :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hCheck).1
  have hDvd : lowerModulus ∣ upperModulus := Nat.pow_dvd_pow 2 (by decide : 1710 ≤ 8950)
  rw [Nat.mod_mod_of_dvd _ hDvd] at hLower
  exact hLower

/-- The full exponent range leaves the stated cofactor margin
below the upper binary modulus. -/
theorem eleven_direct_global_upper_gap {e : ℕ} (heLo : 13094 ≤ e) (heHi : e ≤ 125266)
    (he4 : e % 4 = 2) :
    ((11 : ℕ) ^ e + 123) % 2 ^ 8950 + 244 * 10 ^ 508 * 2 ^ 1709 * 11 ^ 1589 < 2 ^ 8950 := by
  have hCheck := gap_check_of_exponent heLo heHi he4
  unfold gapCheck at hCheck
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hCheck).2

#print axioms eleven_direct_global_lower_gap
#print axioms eleven_direct_global_upper_gap

end OMA.Erdos1052Z11NineDirectElevenGlobalBinaryGaps
