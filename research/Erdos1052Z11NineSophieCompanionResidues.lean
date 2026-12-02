import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NineSophieCompanionResidues

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 110000

private def residueRow (modulus lower upper main middle : ℕ) : Bool :=
  let plus := (main + 1 + middle) % modulus
  let minus := (main + 1 + modulus - middle) % modulus
  decide (lower ≤ plus ∧ plus < upper) && decide (lower ≤ minus ∧ minus < upper)

private def residueRun (modulus lower upper : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | length + 1, main, middle =>
    residueRow modulus lower upper main middle &&
      residueRun modulus lower upper length ((4 * main) % modulus) ((2 * middle) % modulus)

private def residueWindow (modulus lower upper start length : ℕ) : Bool :=
  residueRun modulus lower upper length ((2 : ℕ) ^ (2 * start + 1) % modulus)
    ((2 : ℕ) ^ (start + 1) % modulus)

private theorem next_power (modulus exponent step : ℕ) :
    ((2 : ℕ) ^ step * (2 ^ exponent % modulus)) % modulus =
      (2 : ℕ) ^ (exponent + step) % modulus := by
  have h := Nat.ModEq.mul_left ((2 : ℕ) ^ step) (Nat.mod_modEq ((2 : ℕ) ^ exponent) modulus)
  rw [Nat.add_comm exponent step, pow_add (2 : ℕ) step exponent]
  exact h

private theorem row_of_window {modulus lower upper start length i : ℕ}
    (hWindow : residueWindow modulus lower upper start length = true) (hi : i < length) :
    residueRow modulus lower upper ((2 : ℕ) ^ (2 * (start + i) + 1) % modulus)
      ((2 : ℕ) ^ (start + i + 1) % modulus) = true := by
  induction length generalizing start i with
  | zero => omega
  | succ length ih =>
    rw [residueWindow, residueRun] at hWindow
    obtain ⟨hFirst, hTail⟩ := Bool.and_eq_true_iff.mp hWindow
    cases i with
    | zero => simpa only [Nat.add_zero] using hFirst
    | succ i =>
      have hMain : (4 * ((2 : ℕ) ^ (2 * start + 1) % modulus)) % modulus =
          (2 : ℕ) ^ (2 * (start + 1) + 1) % modulus := by
        rw [show 2 * (start + 1) + 1 = 2 * start + 1 + 2 by omega]
        exact next_power modulus _ 2
      have hMiddle : (2 * ((2 : ℕ) ^ (start + 1) % modulus)) % modulus =
          (2 : ℕ) ^ (start + 1 + 1) % modulus := next_power modulus _ 1
      rw [hMain, hMiddle] at hTail
      have hNext := ih (start := start + 1) (i := i) hTail (by omega)
      rwa [show start + 1 + i = start + (i + 1) by omega] at hNext

private theorem bounds_of_row {modulus lower upper x y : ℕ}
    (hModulus : 0 < modulus) (hy : y ≤ x + 1)
    (hRow : residueRow modulus lower upper (x % modulus) (y % modulus) = true)
    (sign : Bool) :
    let residue := (if sign then x + 1 + y else x + 1 - y) % modulus
    lower ≤ residue ∧ residue < upper := by
  obtain ⟨hPlus, hMinus⟩ := Bool.and_eq_true_iff.mp hRow
  have hX := (Nat.mod_modEq x modulus).add_right 1
  have hY := Nat.mod_modEq y modulus
  cases sign with
  | false =>
    change lower ≤ (x + 1 - y) % modulus ∧ (x + 1 - y) % modulus < upper
    have hSum : x % modulus + 1 + modulus ≡ x + 1 [MOD modulus] := by
      simpa only [Nat.add_zero] using hX.add (Nat.modulus_modEq_zero (n := modulus))
    have hyMod := (Nat.mod_lt y hModulus).le.trans (Nat.le_add_left modulus (x % modulus + 1))
    have hEq : (x % modulus + 1 + modulus - y % modulus) % modulus = (x + 1 - y) % modulus :=
      Nat.ModEq.sub hyMod hy hSum hY
    rw [← hEq]
    exact of_decide_eq_true hMinus
  | true =>
    change lower ≤ (x + 1 + y) % modulus ∧ (x + 1 + y) % modulus < upper
    have hEq : (x % modulus + 1 + y % modulus) % modulus = (x + 1 + y) % modulus := hX.add hY
    rw [← hEq]
    exact of_decide_eq_true hPlus

private def residueBatch (modulus lower upper batch : ℕ) : Bool :=
  (List.range (min 12 (94 - 12 * batch))).all fun i =>
    residueWindow modulus lower upper (4911 + 512 * (12 * batch + i)) 512

private def companionBatch (batch : ℕ) : Bool :=
  residueBatch (11 ^ 499) (10 ^ 513) (11 ^ 499) batch &&
    residueBatch (11 ^ 1000) 0 (11 ^ 1000 - 10 ^ 1032) batch

private theorem batch00 : companionBatch 0 = true := by decide +kernel
private theorem batch01 : companionBatch 1 = true := by decide +kernel
private theorem batch02 : companionBatch 2 = true := by decide +kernel
private theorem batch03 : companionBatch 3 = true := by decide +kernel
private theorem batch04 : companionBatch 4 = true := by decide +kernel
private theorem batch05 : companionBatch 5 = true := by decide +kernel
private theorem batch06 : companionBatch 6 = true := by decide +kernel
private theorem batch07 : companionBatch 7 = true := by decide +kernel
private theorem tail_lower : residueWindow (11 ^ 499) (10 ^ 513) (11 ^ 499) 53039 379 = true := by
  decide +kernel
private theorem tail_upper :
    residueWindow (11 ^ 1000) 0 (11 ^ 1000 - 10 ^ 1032) 53039 379 = true := by
  decide +kernel

private theorem batch_checked {batch : ℕ} (hb : batch < 8) : companionBatch batch = true := by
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

private theorem complete_window_checked {modulus lower upper i : ℕ}
    (hBatches : ∀ b : ℕ, b < 8 → residueBatch modulus lower upper b = true) (hi : i < 94) :
    residueWindow modulus lower upper (4911 + 512 * i) 512 = true := by
  have hBatch := hBatches (i / 12) (by omega)
  have hOffset : i % 12 < min 12 (94 - 12 * (i / 12)) :=
    lt_min (Nat.mod_lt i (by decide)) (by omega)
  unfold residueBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 12) (List.mem_range.mpr hOffset)
  rwa [Nat.div_add_mod] at hWindow

private theorem scan_checked {modulus lower upper a : ℕ}
    (hBatches : ∀ b : ℕ, b < 8 → residueBatch modulus lower upper b = true)
    (hTail : residueWindow modulus lower upper 53039 379 = true)
    (hLo : 4911 ≤ a) (hHi : a ≤ 53417) :
    residueRow modulus lower upper ((2 : ℕ) ^ (2 * a + 1) % modulus)
      ((2 : ℕ) ^ (a + 1) % modulus) = true := by
  by_cases hFull : a < 53039
  · let i := a - 4911
    have hBlock : i / 512 < 94 := by dsimp only [i]; omega
    have hEq : 4911 + 512 * (i / 512) + i % 512 = a := by
      rw [Nat.add_assoc, Nat.div_add_mod]
      exact Nat.add_sub_of_le hLo
    have hRow := row_of_window (complete_window_checked hBatches hBlock) (Nat.mod_lt i (by decide))
    rwa [hEq] at hRow
  · have hOffset : a - 53039 < 379 := by omega
    have hRow := row_of_window hTail hOffset
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hRow

private theorem bounds_of_scan {modulus lower upper u : ℕ} (hModulus : 0 < modulus)
    (hBatches : ∀ b : ℕ, b < 8 → residueBatch modulus lower upper b = true)
    (hTail : residueWindow modulus lower upper 53039 379 = true)
    (hLo : 9823 ≤ u) (hHi : u ≤ 106835) (hOdd : Odd u) (sign : Bool) :
    let r := (if sign then (2 : ℕ) ^ u + 1 + 2 ^ ((u + 1) / 2)
      else 2 ^ u + 1 - 2 ^ ((u + 1) / 2)) % modulus
    lower ≤ r ∧ r < upper := by
  let a := u / 2
  have hU : 2 * a + 1 = u := by
    have hParity := Nat.odd_iff.mp hOdd
    dsimp only [a]
    omega
  have hMid : a + 1 = (u + 1) / 2 := by omega
  have haLo : 4911 ≤ a := by omega
  have haHi : a ≤ 53417 := by omega
  have hRow := scan_checked hBatches hTail haLo haHi
  rw [hU, hMid] at hRow
  have hShift : (2 : ℕ) ^ ((u + 1) / 2) ≤ 2 ^ u + 1 :=
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans (Nat.le_add_right _ _)
  exact bounds_of_row hModulus hShift hRow sign

/-- Both Sophie residues are at least the stated lower margin modulo `11^499`. -/
theorem sophie_companion_residue_lower {u : ℕ} (hLo : 9823 ≤ u) (hHi : u ≤ 106835)
    (hOdd : Odd u) (sign : Bool) :
    10 ^ 513 ≤ (if sign then (2 : ℕ) ^ u + 1 + 2 ^ ((u + 1) / 2)
      else 2 ^ u + 1 - 2 ^ ((u + 1) / 2)) % (11 : ℕ) ^ 499 :=
  (bounds_of_scan (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
    (fun _ hb => (Bool.and_eq_true_iff.mp (batch_checked hb)).1) tail_lower hLo hHi hOdd sign).1

/-- Both Sophie residues have the stated upper margin modulo `11^1000`. -/
theorem sophie_companion_residue_upper {u : ℕ} (hLo : 9823 ≤ u) (hHi : u ≤ 106835)
    (hOdd : Odd u) (sign : Bool) :
    (if sign then (2 : ℕ) ^ u + 1 + 2 ^ ((u + 1) / 2)
      else 2 ^ u + 1 - 2 ^ ((u + 1) / 2)) % (11 : ℕ) ^ 1000 + 10 ^ 1032 < 11 ^ 1000 :=
  Nat.add_lt_of_lt_sub (bounds_of_scan (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
    (fun _ hb => (Bool.and_eq_true_iff.mp (batch_checked hb)).2) tail_upper hLo hHi hOdd sign).2

#print axioms sophie_companion_residue_lower
#print axioms sophie_companion_residue_upper

end OMA.Erdos1052Z11NineSophieCompanionResidues
