import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NineOppositePairBudgetGaps

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 380000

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

private def gapPage (modulus margin page : ℕ) : Bool :=
  (List.range 10).all fun i =>
    gapWindow modulus margin (2 + 2916 * (10 * page + i)) 729

private theorem window_of_page {modulus margin i : ℕ}
    (hPage : gapPage modulus margin (i / 10) = true) :
    gapWindow modulus margin (2 + 2916 * i) 729 = true := by
  unfold gapPage at hPage
  have hWindow := List.all_eq_true.mp hPage (i % 10)
    (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rwa [Nat.div_add_mod] at hWindow

private theorem gap_of_pages {modulus margin e : ℕ}
    (hPages : ∀ page < 13, gapPage modulus margin page = true)
    (heHi : e ≤ 379078) (he4 : e % 4 = 2) :
    (11 : ℕ) ^ e % modulus + margin < modulus := by
  let i := (e - 2) / 4
  have hPage : i / 729 / 10 < 13 := by
    dsimp only [i]
    omega
  have hEq : 2 + 2916 * (i / 729) + 4 * (i % 729) = e := by
    dsimp only [i]
    omega
  have hWindow := window_of_page (i := i / 729) (hPages _ hPage)
  have hGap := gap_of_window hWindow (Nat.mod_lt i (by decide : 0 < (729 : ℕ)))
  rwa [hEq] at hGap

private def oppositePairPage (page : ℕ) : Bool :=
  gapPage (2 ^ 3430) (2 ^ 3412) page && gapPage (2 ^ 3854) (2 ^ 3837) page

private theorem page00 : oppositePairPage 0 = true := by decide +kernel
private theorem page01 : oppositePairPage 1 = true := by decide +kernel
private theorem page02 : oppositePairPage 2 = true := by decide +kernel
private theorem page03 : oppositePairPage 3 = true := by decide +kernel
private theorem page04 : oppositePairPage 4 = true := by decide +kernel
private theorem page05 : oppositePairPage 5 = true := by decide +kernel
private theorem page06 : oppositePairPage 6 = true := by decide +kernel
private theorem page07 : oppositePairPage 7 = true := by decide +kernel
private theorem page08 : oppositePairPage 8 = true := by decide +kernel
private theorem page09 : oppositePairPage 9 = true := by decide +kernel
private theorem page10 : oppositePairPage 10 = true := by decide +kernel
private theorem page11 : oppositePairPage 11 = true := by decide +kernel
private theorem page12 : oppositePairPage 12 = true := by decide +kernel

private theorem opposite_pair_page_checked {page : ℕ} (hp : page < 13) : oppositePairPage page = true := by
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

/-- The residue modulo `2^3430` leaves a margin of `2^3412`. -/
theorem nine_opposite_pair_upper_gap_3430 {e : ℕ} (heHi : e ≤ 379078)
    (he4 : e % 4 = 2) : (11 : ℕ) ^ e % 2 ^ 3430 + 2 ^ 3412 < 2 ^ 3430 := by
  exact gap_of_pages (fun _ hp => (Bool.and_eq_true_iff.mp (opposite_pair_page_checked hp)).1)
    heHi he4

/-- The residue modulo `2^3854` leaves a margin of `2^3837`. -/
theorem nine_opposite_pair_upper_gap_3854 {e : ℕ} (heHi : e ≤ 379078)
    (he4 : e % 4 = 2) : (11 : ℕ) ^ e % 2 ^ 3854 + 2 ^ 3837 < 2 ^ 3854 := by
  exact gap_of_pages (fun _ hp => (Bool.and_eq_true_iff.mp (opposite_pair_page_checked hp)).2)
    heHi he4

#print axioms nine_opposite_pair_upper_gap_3430
#print axioms nine_opposite_pair_upper_gap_3854

end OMA.Erdos1052Z11NineOppositePairBudgetGaps
