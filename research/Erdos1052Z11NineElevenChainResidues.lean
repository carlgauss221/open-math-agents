import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NineElevenChainResidues

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 65000

private def residueRun (modulus margin : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | length + 1, residue =>
    decide (residue + margin < modulus) &&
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
    (11 : ℕ) ^ (start + 4 * i) % modulus + margin < modulus := by
  induction length generalizing start i with
  | zero => omega
  | succ length ih =>
    rw [residueWindow, residueRun] at hWindow
    obtain ⟨hFirst, hTail⟩ := Bool.and_eq_true_iff.mp hWindow
    cases i with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using of_decide_eq_true hFirst
    | succ i =>
      rw [next_residue] at hTail
      have hBound := ih (start := start + 4) (i := i) hTail (by omega)
      rwa [show start + 4 + 4 * i = start + 4 * (i + 1) by omega] at hBound

private def residueBatch (modulus margin batch : ℕ) : Bool :=
  (List.range 6).all fun i => residueWindow modulus margin (13094 + 2048 * (6 * batch + i)) 512

private theorem batch_zero : residueBatch (2 ^ 5200) (2 ^ 5110) 0 = true := by decide +kernel
private theorem batch_one : residueBatch (2 ^ 5200) (2 ^ 5110) 1 = true := by decide +kernel
private theorem batch_two : residueBatch (2 ^ 5200) (2 ^ 5110) 2 = true := by decide +kernel
private theorem batch_three : residueBatch (2 ^ 5200) (2 ^ 5110) 3 = true := by decide +kernel
private theorem tail_checked : residueWindow (2 ^ 5200) (2 ^ 5110) 62246 344 = true := by
  decide +kernel

private theorem batch_checked {batch : ℕ} (hb : batch < 4) :
    residueBatch (2 ^ 5200) (2 ^ 5110) batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · exact batch_zero
  · exact batch_one
  · exact batch_two
  · exact batch_three

private theorem complete_window_checked {i : ℕ} (hi : i < 24) :
    residueWindow (2 ^ 5200) (2 ^ 5110) (13094 + 2048 * i) 512 = true := by
  have hBatch := batch_checked (batch := i / 6) (by omega)
  unfold residueBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 6)
    (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rwa [Nat.div_add_mod] at hWindow

/-- The terminal correction fits below the modulus for every exponent in this chain window. -/
theorem eleven_chain_residue_gap {e : ℕ} (heLo : 13094 ≤ e) (heHi : e ≤ 63618)
    (he4 : e % 4 = 2) : (11 : ℕ) ^ e % 2 ^ 5200 + 2 ^ 5110 < 2 ^ 5200 := by
  by_cases hFull : e < 62246
  · let i := (e - 13094) / 4
    have hBlock : i / 512 < 24 := by dsimp only [i]; omega
    have hEq : 13094 + 2048 * (i / 512) + 4 * (i % 512) = e := by
      dsimp only [i]
      omega
    have hBound := bound_of_window (complete_window_checked hBlock)
      (Nat.mod_lt i (by decide : 0 < (512 : ℕ)))
    rwa [hEq] at hBound
  · let i := (e - 62246) / 4
    have hIndex : i < 344 := by dsimp only [i]; omega
    have hEq : 62246 + 4 * i = e := by dsimp only [i]; omega
    have hBound := bound_of_window tail_checked hIndex
    rwa [hEq] at hBound

#print axioms eleven_chain_residue_gap

end OMA.Erdos1052Z11NineElevenChainResidues
