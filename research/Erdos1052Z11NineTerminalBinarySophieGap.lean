import Erdos1052Z11NestedSophieDivisibility
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NineTerminalBinarySophieGap

open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 110000

private def modulus : ℕ := 11 ^ 512

private def correction : ℕ := 5 * (2 * 11 ^ 3 * 10 ^ 508 + 1)

private def powerResidue (u : ℕ) : ℕ := 2 ^ u % modulus

private theorem power_residue_step (u k : ℕ) :
    (2 ^ k * powerResidue u) % modulus = powerResidue (u + k) := by
  have h := Nat.ModEq.mul_left (2 ^ k) (Nat.mod_modEq ((2 : ℕ) ^ u) modulus)
  unfold powerResidue
  rw [Nat.add_comm u k, pow_add]
  exact h

private theorem plus_residue (u : ℕ) :
    (powerResidue u + 1 + powerResidue ((u + 1) / 2)) % modulus = sophiePlus u % modulus :=
  ((Nat.mod_modEq ((2 : ℕ) ^ u) modulus).add_right 1).add
    (Nat.mod_modEq ((2 : ℕ) ^ ((u + 1) / 2)) modulus)

private theorem minus_residue (u : ℕ) :
    (powerResidue u + 1 + modulus - powerResidue ((u + 1) / 2)) % modulus =
      sophieMinus u % modulus := by
  have hShift : (2 : ℕ) ^ ((u + 1) / 2) ≤ 2 ^ u + 1 :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show (u + 1) / 2 ≤ u by omega)).trans
      (Nat.le_add_right _ _)
  have hResidueShift : powerResidue ((u + 1) / 2) ≤ powerResidue u + 1 + modulus := by
    have hb : powerResidue ((u + 1) / 2) < modulus :=
      Nat.mod_lt _ (by decide : 0 < modulus)
    omega
  have hModulus : modulus ≡ 0 [MOD modulus] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hAdd : powerResidue u + 1 + modulus ≡ (2 : ℕ) ^ u + 1 [MOD modulus] := by
    simpa only [powerResidue, Nat.add_zero] using
      ((Nat.mod_modEq ((2 : ℕ) ^ u) modulus).add_right 1).add hModulus
  exact Nat.ModEq.sub hResidueShift hShift hAdd
    (Nat.mod_modEq ((2 : ℕ) ^ ((u + 1) / 2)) modulus)

private def residueCheck (a b : ℕ) : Bool :=
  decide ((a + 1 + b) % modulus + correction < modulus ∧
    (a + 1 + modulus - b) % modulus + correction < modulus)

private def gapRun : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | length + 1, a, b =>
    residueCheck a b && gapRun length ((4 * a) % modulus) ((2 * b) % modulus)

private def gapWindow (start length : ℕ) : Bool :=
  gapRun length (powerResidue start) (powerResidue ((start + 1) / 2))

private theorem gap_of_window {start length i : ℕ}
    (hWindow : gapWindow start length = true) (hi : i < length) :
    sophiePlus (start + 2 * i) % modulus + correction < modulus ∧
      sophieMinus (start + 2 * i) % modulus + correction < modulus := by
  induction length generalizing start i with
  | zero => omega
  | succ length ih =>
    rw [gapWindow, gapRun] at hWindow
    obtain ⟨hFirst, hTail⟩ := Bool.and_eq_true_iff.mp hWindow
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [← plus_residue start, ← minus_residue start]
      exact of_decide_eq_true hFirst
    | succ i =>
      have hNextA : (4 * powerResidue start) % modulus = powerResidue (start + 2) :=
        power_residue_step start 2
      have hNextB :
          (2 * powerResidue ((start + 1) / 2)) % modulus =
            powerResidue ((start + 2 + 1) / 2) := by
        rw [show (start + 2 + 1) / 2 = (start + 1) / 2 + 1 by omega]
        exact power_residue_step ((start + 1) / 2) 1
      rw [hNextA, hNextB] at hTail
      have hGap := ih (start := start + 2) (i := i) hTail (by omega)
      rwa [show start + 2 + 2 * i = start + 2 * (i + 1) by omega] at hGap

private def gapPage (page : ℕ) : Bool :=
  (List.range 8).all fun i =>
    let window := 8 * page + i
    gapWindow (60001 + 1024 * window) (min 512 (23418 - 512 * window))

private theorem page00 : gapPage 0 = true := by decide +kernel
private theorem page01 : gapPage 1 = true := by decide +kernel
private theorem page02 : gapPage 2 = true := by decide +kernel
private theorem page03 : gapPage 3 = true := by decide +kernel
private theorem page04 : gapPage 4 = true := by decide +kernel
private theorem page05 : gapPage 5 = true := by decide +kernel

private theorem page_checked {page : ℕ} (hp : page < 6) : gapPage page = true := by
  have hCases : page = 0 ∨ page = 1 ∨ page = 2 ∨ page = 3 ∨ page = 4 ∨ page = 5 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact page00
  · exact page01
  · exact page02
  · exact page03
  · exact page04
  · exact page05

private theorem window_checked {i : ℕ} (hi : i < 48) :
    gapWindow (60001 + 1024 * i) (min 512 (23418 - 512 * i)) = true := by
  have hPage := page_checked (page := i / 8) (by omega)
  unfold gapPage at hPage
  have hWindow := List.all_eq_true.mp hPage (i % 8)
    (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rwa [Nat.div_add_mod] at hWindow

/-- Both Sophie residues leave room for the terminal successor correction. -/
theorem nine_terminal_binary_sophie_gap_512 {u : ℕ} (huLo : 60001 ≤ u) (huHi : u ≤ 106835)
    (huOdd : Odd u) (sign : Bool) :
    (if sign then sophiePlus u else sophieMinus u) % 11 ^ 512 +
      5 * (2 * 11 ^ 3 * 10 ^ 508 + 1) < 11 ^ 512 := by
  let i := (u - 60001) / 2
  have huParity := Nat.odd_iff.mp huOdd
  have hi : i < 23418 := by
    dsimp only [i]
    omega
  have hPos : i % 512 < min 512 (23418 - 512 * (i / 512)) :=
    lt_min (Nat.mod_lt i (by decide)) (by omega)
  have hGap := gap_of_window (window_checked (i := i / 512) (by omega)) hPos
  have hEq : 60001 + 1024 * (i / 512) + 2 * (i % 512) = u := by
    dsimp only [i]
    omega
  rw [hEq] at hGap
  cases sign
  · exact hGap.2
  · exact hGap.1

#print axioms nine_terminal_binary_sophie_gap_512

end OMA.Erdos1052Z11NineTerminalBinarySophieGap
