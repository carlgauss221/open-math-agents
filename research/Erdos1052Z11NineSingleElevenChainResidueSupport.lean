import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NineSingleElevenChainResidues

set_option Elab.async false

/-- The six mixed moduli used for the consecutive ranges of eleven-adic valuations. -/
def chainMixedModulus (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => 2 ^ 1452 * 11 ^ 80
  | 1 => 2 ^ 1176 * 11 ^ 160
  | 2 => 2 ^ 899 * 11 ^ 240
  | 3 => 2 ^ 622 * 11 ^ 320
  | 4 => 2 ^ 345 * 11 ^ 400
  | _ => 2 ^ 307 * 11 ^ 480

private def residueRun (modulus correction : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, r =>
    decide (r + correction < modulus) &&
      residueRun modulus correction len ((121 * r) % modulus)

private def checkResidueWindow (modulus correction start width : ℕ) : Bool :=
  residueRun modulus correction width ((11 : ℕ) ^ (2 * start) % modulus)

private theorem next_residue (modulus t : ℕ) :
    (121 * ((11 : ℕ) ^ (2 * t) % modulus)) % modulus =
      (11 : ℕ) ^ (2 * (t + 1)) % modulus := by
  have h := Nat.ModEq.mul_left 121 (Nat.mod_modEq ((11 : ℕ) ^ (2 * t)) modulus)
  rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add (11 : ℕ) 2 (2 * t)]
  exact h

private theorem residue_of_checked_window {modulus correction start width i : ℕ}
    (hCheck : checkResidueWindow modulus correction start width = true) (hi : i < width) :
    (11 : ℕ) ^ (2 * (start + i)) % modulus + correction < modulus := by
  induction width generalizing start i with
  | zero => omega
  | succ width ih =>
    unfold checkResidueWindow at hCheck
    rw [residueRun] at hCheck
    obtain ⟨hFirst,hRest⟩ := Bool.and_eq_true_iff.mp hCheck
    cases i with
    | zero => simpa only [Nat.add_zero] using (of_decide_eq_true hFirst)
    | succ i =>
      rw [next_residue] at hRest
      have hNext := ih (start := start + 1) (i := i) hRest (by omega)
      rwa [show start + 1 + i = start + (i + 1) by omega] at hNext

/-- Check a batch of complete windows of length 1024. -/
def chainResidueBatchCheck (modulus correction batch : ℕ) : Bool :=
  (List.range (min 8 (122 - 8 * batch))).all (fun i =>
    checkResidueWindow modulus correction (1024 * (8 * batch + i)) 1024)

/-- Check the final six indices of the window. -/
def chainResidueTailCheck (modulus correction : ℕ) : Bool :=
  checkResidueWindow modulus correction 124928 6

private theorem full_window_checked {modulus correction i : ℕ}
    (hBatches : ∀ b : ℕ, b < 16 → chainResidueBatchCheck modulus correction b = true)
    (hi : i < 122) :
    checkResidueWindow modulus correction (1024 * i) 1024 = true := by
  have hBatch := hBatches (i / 8) (by omega)
  have hOffset : i % 8 < min 8 (122 - 8 * (i / 8)) :=
    lt_min (Nat.mod_lt _ (by decide)) (by omega)
  unfold chainResidueBatchCheck at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 8) (List.mem_range.mpr hOffset)
  rwa [Nat.div_add_mod i 8] at hWindow

/-- The complete windows and their tail certify the bound at each half-exponent. -/
theorem chain_residue_of_checked_batches {modulus correction t : ℕ}
    (hBatches : ∀ b : ℕ, b < 16 → chainResidueBatchCheck modulus correction b = true)
    (hTail : chainResidueTailCheck modulus correction = true) (ht : t ≤ 124933) :
    (11 : ℕ) ^ (2 * t) % modulus + correction < modulus := by
  by_cases hFull : t < 124928
  · have hBlock : t / 1024 < 122 := by omega
    have hBound := residue_of_checked_window (full_window_checked hBatches hBlock)
      (Nat.mod_lt t (by decide : 0 < (1024 : ℕ)))
    rwa [Nat.div_add_mod t 1024] at hBound
  · have hOffset : t - 124928 < 6 := by omega
    have hBound := residue_of_checked_window hTail hOffset
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hBound

#print axioms chain_residue_of_checked_batches

end OMA.Erdos1052Z11NineSingleElevenChainResidues
