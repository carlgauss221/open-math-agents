import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NineDirectElevenBinaryResidues

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000

private def residueRun (modulus margin : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | length + 1, residue =>
    decide (margin < (residue + 123) % modulus) &&
      residueRun modulus margin length ((14641 * residue) % modulus)

private def residueWindow (modulus margin start length : ℕ) : Bool :=
  residueRun modulus margin length ((11 : ℕ) ^ start % modulus)

private theorem next_residue (modulus e : ℕ) :
    (14641 * ((11 : ℕ) ^ e % modulus)) % modulus = (11 : ℕ) ^ (e + 4) % modulus := by
  have h := Nat.ModEq.mul_left 14641 (Nat.mod_modEq ((11 : ℕ) ^ e) modulus)
  rw [Nat.add_comm e 4, pow_add (11 : ℕ) 4 e]
  exact h

private theorem bound_of_window {modulus margin start length i : ℕ}
    (hWindow : residueWindow modulus margin start length = true) (hi : i < length) :
    margin < ((11 : ℕ) ^ (start + 4 * i) + 123) % modulus := by
  induction length generalizing start i with
  | zero => omega
  | succ length ih =>
    rw [residueWindow, residueRun] at hWindow
    obtain ⟨hFirst, hTail⟩ := Bool.and_eq_true_iff.mp hWindow
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      have h := (Nat.mod_modEq ((11 : ℕ) ^ start) modulus).add_right 123
      change ((((11 : ℕ) ^ start % modulus) + 123) % modulus) =
        (((11 : ℕ) ^ start + 123) % modulus) at h
      rw [← h]
      exact of_decide_eq_true hFirst
    | succ i =>
      rw [next_residue] at hTail
      have hBound := ih (start := start + 4) (i := i) hTail (by omega)
      rwa [show start + 4 + 4 * i = start + 4 * (i + 1) by omega] at hBound

private def residueBatch (modulus margin batch : ℕ) : Bool :=
  (List.range 5).all fun i => residueWindow modulus margin (13094 + 2048 * (5 * batch + i)) 512

private theorem batch00 : residueBatch (2 ^ 1710) (244 * 10 ^ 508) 0 = true := by decide +kernel
private theorem batch01 : residueBatch (2 ^ 1710) (244 * 10 ^ 508) 1 = true := by decide +kernel
private theorem batch02 : residueBatch (2 ^ 1710) (244 * 10 ^ 508) 2 = true := by decide +kernel
private theorem batch03 : residueBatch (2 ^ 1710) (244 * 10 ^ 508) 3 = true := by decide +kernel
private theorem batch04 : residueBatch (2 ^ 1710) (244 * 10 ^ 508) 4 = true := by decide +kernel
private theorem batch05 : residueBatch (2 ^ 1710) (244 * 10 ^ 508) 5 = true := by decide +kernel
private theorem batch06 : residueBatch (2 ^ 1710) (244 * 10 ^ 508) 6 = true := by decide +kernel
private theorem batch07 : residueBatch (2 ^ 1710) (244 * 10 ^ 508) 7 = true := by decide +kernel
private theorem tail_checked : residueWindow (2 ^ 1710) (244 * 10 ^ 508) 95014 339 = true := by
  decide +kernel

private theorem batch_checked {batch : ℕ} (hb : batch < 8) :
    residueBatch (2 ^ 1710) (244 * 10 ^ 508) batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 ∨
      batch = 4 ∨ batch = 5 ∨ batch = 6 ∨ batch = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact batch00
  · exact batch01
  · exact batch02
  · exact batch03
  · exact batch04
  · exact batch05
  · exact batch06
  · exact batch07

private theorem complete_window_checked {i : ℕ} (hi : i < 40) :
    residueWindow (2 ^ 1710) (244 * 10 ^ 508) (13094 + 2048 * i) 512 = true := by
  have hBatch := batch_checked (batch := i / 5) (by omega)
  unfold residueBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 5)
    (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rwa [Nat.div_add_mod] at hWindow

/-- The eleven seed successor has a remainder larger than the ordinary cofactor
bound at this binary modulus throughout the two-leaf exponent window. -/
theorem eleven_direct_leaves_binary_residue_gt {e : ℕ} (heLo : 13094 ≤ e) (heHi : e ≤ 96366)
    (he4 : e % 4 = 2) : 244 * 10 ^ 508 < ((11 : ℕ) ^ e + 123) % 2 ^ 1710 := by
  by_cases hFull : e < 95014
  · let i := (e - 13094) / 4
    have hBlock : i / 512 < 40 := by dsimp only [i]; omega
    have hEq : 13094 + 2048 * (i / 512) + 4 * (i % 512) = e := by
      dsimp only [i]
      omega
    have hBound := bound_of_window (complete_window_checked hBlock)
      (Nat.mod_lt i (by decide : 0 < (512 : ℕ)))
    rwa [hEq] at hBound
  · let i := (e - 95014) / 4
    have hIndex : i < 339 := by dsimp only [i]; omega
    have hEq : 95014 + 4 * i = e := by dsimp only [i]; omega
    have hBound := bound_of_window tail_checked hIndex
    rwa [hEq] at hBound

#print axioms eleven_direct_leaves_binary_residue_gt

end OMA.Erdos1052Z11NineDirectElevenBinaryResidues
