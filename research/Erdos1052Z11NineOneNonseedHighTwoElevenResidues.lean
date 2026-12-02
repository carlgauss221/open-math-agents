import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NineOneNonseedHighTwoElevenResidues

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 380000

private def modulus : ℕ := 2 ^ 6867

private def cofactorBound : ℕ := 1 + 59292 * 10 ^ 426 * 11 ^ 1566

private def gapRun : ℕ → ℕ → Bool
  | 0, _ => true
  | length + 1, residue =>
    decide (residue + cofactorBound < modulus) &&
      gapRun length ((14641 * residue) % modulus)

private def gapWindow (start length : ℕ) : Bool :=
  gapRun length ((11 : ℕ) ^ start % modulus)

private theorem next_residue (e : ℕ) :
    (14641 * ((11 : ℕ) ^ e % modulus)) % modulus = (11 : ℕ) ^ (e + 4) % modulus := by
  have h := Nat.ModEq.mul_left 14641 (Nat.mod_modEq ((11 : ℕ) ^ e) modulus)
  rw [Nat.add_comm e 4, pow_add (11 : ℕ) 4 e]
  exact h

private theorem gap_of_window {start length i : ℕ}
    (hWindow : gapWindow start length = true) (hi : i < length) :
    (11 : ℕ) ^ (start + 4 * i) % modulus + cofactorBound < modulus := by
  induction length generalizing start i with
  | zero => omega
  | succ length ih =>
    rw [gapWindow, gapRun] at hWindow
    obtain ⟨hFirst, hTail⟩ := Bool.and_eq_true_iff.mp hWindow
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      exact of_decide_eq_true hFirst
    | succ i =>
      rw [next_residue] at hTail
      have hGap := ih (start := start + 4) (i := i) hTail (by omega)
      rwa [show start + 4 + 4 * i = start + 4 * (i + 1) by omega] at hGap

private def gapPage (page : ℕ) : Bool :=
  (List.range 10).all fun i => gapWindow (2 + 2916 * (10 * page + i)) 729

private theorem page00 : gapPage 0 = true := by decide +kernel
private theorem page01 : gapPage 1 = true := by decide +kernel
private theorem page02 : gapPage 2 = true := by decide +kernel
private theorem page03 : gapPage 3 = true := by decide +kernel
private theorem page04 : gapPage 4 = true := by decide +kernel
private theorem page05 : gapPage 5 = true := by decide +kernel
private theorem page06 : gapPage 6 = true := by decide +kernel
private theorem page07 : gapPage 7 = true := by decide +kernel
private theorem page08 : gapPage 8 = true := by decide +kernel
private theorem page09 : gapPage 9 = true := by decide +kernel
private theorem page10 : gapPage 10 = true := by decide +kernel
private theorem page11 : gapPage 11 = true := by decide +kernel
private theorem page12 : gapPage 12 = true := by decide +kernel

private theorem page_checked {page : ℕ} (hp : page < 13) : gapPage page = true := by
  have hCases : page = 0 ∨ page = 1 ∨ page = 2 ∨ page = 3 ∨
      page = 4 ∨ page = 5 ∨ page = 6 ∨ page = 7 ∨
      page = 8 ∨ page = 9 ∨ page = 10 ∨ page = 11 ∨ page = 12 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact page00
  · exact page01
  · exact page02
  · exact page03
  · exact page04
  · exact page05
  · exact page06
  · exact page07
  · exact page08
  · exact page09
  · exact page10
  · exact page11
  · exact page12

private theorem window_checked {i : ℕ} (hi : i < 130) :
    gapWindow (2 + 2916 * i) 729 = true := by
  have hPage := page_checked (page := i / 10) (by omega)
  unfold gapPage at hPage
  have hWindow := List.all_eq_true.mp hPage (i % 10)
    (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rwa [Nat.div_add_mod] at hWindow

/-- The binary residue of the eleven power leaves room for the cofactor bound
throughout the terminal exponent window. -/
theorem nine_one_nonseed_high_two_eleven_upper_gap {e : ℕ} (heHi : e ≤ 379078)
    (he4 : e % 4 = 2) : ((11 : ℕ) ^ e) % 2 ^ 6867 + (1 + 59292 * 10 ^ 426 * 11 ^ 1566) < 2 ^ 6867 := by
  change ((11 : ℕ) ^ e) % modulus + cofactorBound < modulus
  let i := (e - 2) / 4
  have hBlock : i / 729 < 130 := by
    dsimp only [i]
    omega
  have hEq : 2 + 2916 * (i / 729) + 4 * (i % 729) = e := by
    dsimp only [i]
    omega
  have hGap := gap_of_window (window_checked hBlock)
    (Nat.mod_lt i (by decide : 0 < (729 : ℕ)))
  rwa [hEq] at hGap

#print axioms nine_one_nonseed_high_two_eleven_upper_gap

end OMA.Erdos1052Z11NineOneNonseedHighTwoElevenResidues
