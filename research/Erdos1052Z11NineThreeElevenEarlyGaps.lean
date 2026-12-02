import Erdos1052Z11NineTwoElevenGap2742

namespace OMA.Erdos1052Z11NineThreeElevenEarlyGaps

open OMA.Erdos1052Z11NineTwoElevenGap2742 (nine_two_eleven_upper_gap_2742)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 450000

private def gapRun (modulus margin : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | length + 1, residue =>
    decide (residue + margin < modulus) &&
      gapRun modulus margin length ((14641 * residue) % modulus)

private def gapWindow (modulus margin start length : ℕ) : Bool :=
  gapRun modulus margin length ((11 : ℕ) ^ start % modulus)

private theorem next_residue (modulus e : ℕ) :
    (14641 * ((11 : ℕ) ^ e % modulus)) % modulus = (11 : ℕ) ^ (e + 4) % modulus := by
  have h := Nat.ModEq.mul_left 14641 (Nat.mod_modEq ((11 : ℕ) ^ e) modulus)
  rw [Nat.add_comm e 4, pow_add (11 : ℕ) 4 e]
  exact h

private theorem gap_of_window {modulus margin start length i : ℕ}
    (hWindow : gapWindow modulus margin start length = true) (hi : i < length) :
    (11 : ℕ) ^ (start + 4 * i) % modulus + margin < modulus := by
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

private def gapPage (modulus margin start page : ℕ) : Bool :=
  (List.range 8).all fun i => gapWindow modulus margin (start + 2048 * (8 * page + i)) 512

private theorem window_of_page {modulus margin start i : ℕ}
    (hPage : gapPage modulus margin start (i / 8) = true) :
    gapWindow modulus margin (start + 2048 * i) 512 = true := by
  unfold gapPage at hPage
  have hWindow := List.all_eq_true.mp hPage (i % 8)
    (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rwa [Nat.div_add_mod] at hWindow

private def page2742 (page : ℕ) : Bool := gapPage (2 ^ 2742) (2 ^ 2722) 379082 page

private theorem page2742_00 : page2742 0 = true := by decide +kernel
private theorem page2742_01 : page2742 1 = true := by decide +kernel
private theorem page2742_02 : page2742 2 = true := by decide +kernel
private theorem page2742_03 : page2742 3 = true := by decide +kernel

private theorem page2742_checked {page : ℕ} (hp : page < 4) : page2742 page = true := by
  have hCases : page = 0 ∨ page = 1 ∨ page = 2 ∨ page = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · exact page2742_00
  · exact page2742_01
  · exact page2742_02
  · exact page2742_03

private def page3102 (page : ℕ) : Bool := gapPage (2 ^ 3102) (2 ^ 3084) 2 page

private theorem page3102_00 : page3102 0 = true := by decide +kernel
private theorem page3102_01 : page3102 1 = true := by decide +kernel
private theorem page3102_02 : page3102 2 = true := by decide +kernel
private theorem page3102_03 : page3102 3 = true := by decide +kernel
private theorem page3102_04 : page3102 4 = true := by decide +kernel
private theorem page3102_05 : page3102 5 = true := by decide +kernel
private theorem page3102_06 : page3102 6 = true := by decide +kernel
private theorem page3102_07 : page3102 7 = true := by decide +kernel
private theorem page3102_08 : page3102 8 = true := by decide +kernel
private theorem page3102_09 : page3102 9 = true := by decide +kernel
private theorem page3102_10 : page3102 10 = true := by decide +kernel
private theorem page3102_11 : page3102 11 = true := by decide +kernel
private theorem page3102_12 : page3102 12 = true := by decide +kernel
private theorem page3102_13 : page3102 13 = true := by decide +kernel
private theorem page3102_14 : page3102 14 = true := by decide +kernel
private theorem page3102_15 : page3102 15 = true := by decide +kernel
private theorem page3102_16 : page3102 16 = true := by decide +kernel
private theorem page3102_17 : page3102 17 = true := by decide +kernel
private theorem page3102_18 : page3102 18 = true := by decide +kernel
private theorem page3102_19 : page3102 19 = true := by decide +kernel
private theorem page3102_20 : page3102 20 = true := by decide +kernel
private theorem page3102_21 : page3102 21 = true := by decide +kernel
private theorem page3102_22 : page3102 22 = true := by decide +kernel
private theorem page3102_23 : page3102 23 = true := by decide +kernel
private theorem page3102_24 : page3102 24 = true := by decide +kernel
private theorem page3102_25 : page3102 25 = true := by decide +kernel
private theorem page3102_26 : page3102 26 = true := by decide +kernel

private theorem page3102_checked {page : ℕ} (hp : page < 27) : page3102 page = true := by
  have hCases : page = 0 ∨ page = 1 ∨ page = 2 ∨ page = 3 ∨ page = 4 ∨
      page = 5 ∨ page = 6 ∨ page = 7 ∨ page = 8 ∨ page = 9 ∨
      page = 10 ∨ page = 11 ∨ page = 12 ∨ page = 13 ∨ page = 14 ∨
      page = 15 ∨ page = 16 ∨ page = 17 ∨ page = 18 ∨ page = 19 ∨
      page = 20 ∨ page = 21 ∨ page = 22 ∨ page = 23 ∨ page = 24 ∨
      page = 25 ∨ page = 26 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact page3102_00
  · exact page3102_01
  · exact page3102_02
  · exact page3102_03
  · exact page3102_04
  · exact page3102_05
  · exact page3102_06
  · exact page3102_07
  · exact page3102_08
  · exact page3102_09
  · exact page3102_10
  · exact page3102_11
  · exact page3102_12
  · exact page3102_13
  · exact page3102_14
  · exact page3102_15
  · exact page3102_16
  · exact page3102_17
  · exact page3102_18
  · exact page3102_19
  · exact page3102_20
  · exact page3102_21
  · exact page3102_22
  · exact page3102_23
  · exact page3102_24
  · exact page3102_25
  · exact page3102_26


/-- The earlier binary margin extends through the three-factor exponent range. -/
theorem nine_three_eleven_upper_gap_2742 {e : ℕ} (heHi : e ≤ 442210)
    (he4 : e % 4 = 2) : (11 : ℕ) ^ e % 2 ^ 2742 + 2 ^ 2722 < 2 ^ 2742 := by
  by_cases hPrefix : e ≤ 379078
  · exact nine_two_eleven_upper_gap_2742 hPrefix he4
  · let i := (e - 379082) / 4
    have hPage : i / 512 / 8 < 4 := by
      dsimp only [i]
      omega
    have hEq : 379082 + 2048 * (i / 512) + 4 * (i % 512) = e := by
      dsimp only [i]
      omega
    have hWindow := window_of_page (i := i / 512) (page2742_checked hPage)
    have hGap := gap_of_window hWindow (Nat.mod_lt i (by decide : 0 < (512 : ℕ)))
    rwa [hEq] at hGap

/-- The second early binary margin holds on the same exponent range. -/
theorem nine_three_eleven_upper_gap_3102 {e : ℕ} (heHi : e ≤ 442210)
    (he4 : e % 4 = 2) : (11 : ℕ) ^ e % 2 ^ 3102 + 2 ^ 3084 < 2 ^ 3102 := by
  let i := (e - 2) / 4
  have hPage : i / 512 / 8 < 27 := by
    dsimp only [i]
    omega
  have hEq : 2 + 2048 * (i / 512) + 4 * (i % 512) = e := by
    dsimp only [i]
    omega
  have hWindow := window_of_page (i := i / 512) (page3102_checked hPage)
  have hGap := gap_of_window hWindow (Nat.mod_lt i (by decide : 0 < (512 : ℕ)))
  rwa [hEq] at hGap

#print axioms nine_three_eleven_upper_gap_2742
#print axioms nine_three_eleven_upper_gap_3102

end OMA.Erdos1052Z11NineThreeElevenEarlyGaps
