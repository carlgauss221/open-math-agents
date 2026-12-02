import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NineThreeElevenGap88738

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 450000

private def modulus : ℕ := 2 ^ 88738

private def margin : ℕ := 2 ^ 88700

private def residueLimit : ℕ := modulus - margin

private def gapRun : ℕ → ℕ → Bool
  | 0, _ => true
  | length + 1, residue =>
    decide (residue < residueLimit) &&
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
    (11 : ℕ) ^ (start + 4 * i) % modulus < residueLimit := by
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
  (List.range 8).all fun i => gapWindow (2 + 2048 * (8 * page + i)) 512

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
private theorem page13 : gapPage 13 = true := by decide +kernel
private theorem page14 : gapPage 14 = true := by decide +kernel
private theorem page15 : gapPage 15 = true := by decide +kernel
private theorem page16 : gapPage 16 = true := by decide +kernel
private theorem page17 : gapPage 17 = true := by decide +kernel
private theorem page18 : gapPage 18 = true := by decide +kernel
private theorem page19 : gapPage 19 = true := by decide +kernel
private theorem page20 : gapPage 20 = true := by decide +kernel
private theorem page21 : gapPage 21 = true := by decide +kernel
private theorem page22 : gapPage 22 = true := by decide +kernel
private theorem page23 : gapPage 23 = true := by decide +kernel
private theorem page24 : gapPage 24 = true := by decide +kernel
private theorem page25 : gapPage 25 = true := by decide +kernel
private theorem page26 : gapPage 26 = true := by decide +kernel

private theorem page_checked {page : ℕ} (hp : page < 27) : gapPage page = true := by
  have hCases : page = 0 ∨ page = 1 ∨ page = 2 ∨ page = 3 ∨ page = 4 ∨
      page = 5 ∨ page = 6 ∨ page = 7 ∨ page = 8 ∨ page = 9 ∨
      page = 10 ∨ page = 11 ∨ page = 12 ∨ page = 13 ∨ page = 14 ∨
      page = 15 ∨ page = 16 ∨ page = 17 ∨ page = 18 ∨ page = 19 ∨
      page = 20 ∨ page = 21 ∨ page = 22 ∨ page = 23 ∨ page = 24 ∨
      page = 25 ∨ page = 26 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact page13
  · exact page14
  · exact page15
  · exact page16
  · exact page17
  · exact page18
  · exact page19
  · exact page20
  · exact page21
  · exact page22
  · exact page23
  · exact page24
  · exact page25
  · exact page26


private theorem window_checked {i : ℕ} (hi : i < 216) :
    gapWindow (2 + 2048 * i) 512 = true := by
  have hPage := page_checked (page := i / 8) (by omega)
  unfold gapPage at hPage
  have hWindow := List.all_eq_true.mp hPage (i % 8)
    (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rwa [Nat.div_add_mod] at hWindow

/-- The eleven power leaves the stated binary margin throughout the
three-factor exponent window. -/
theorem nine_three_eleven_upper_gap_88738 {e : ℕ} (heHi : e ≤ 442210)
    (he4 : e % 4 = 2) : (11 : ℕ) ^ e % 2 ^ 88738 + 2 ^ 88700 < 2 ^ 88738 := by
  let i := (e - 2) / 4
  have hBlock : i / 512 < 216 := by
    dsimp only [i]
    omega
  have hEq : 2 + 2048 * (i / 512) + 4 * (i % 512) = e := by
    dsimp only [i]
    omega
  have hGap := gap_of_window (window_checked hBlock)
    (Nat.mod_lt i (by decide : 0 < (512 : ℕ)))
  rw [hEq] at hGap
  change (11 : ℕ) ^ e % modulus + margin < modulus
  calc
    _ < residueLimit + margin := Nat.add_lt_add_right hGap margin
    _ = modulus := Nat.sub_add_cancel (Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 88700 ≤ 88738))

#print axioms nine_three_eleven_upper_gap_88738

end OMA.Erdos1052Z11NineThreeElevenGap88738
