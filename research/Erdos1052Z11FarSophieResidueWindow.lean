import Erdos1052Z11NestedSophieDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSophieResidueWindow

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open private sophie_shift_le from Erdos1052Z11NestedSophieDivisibility

set_option maxRecDepth 16000
set_option exponentiation.threshold 53000

def farSophieModulus : ℕ := 11 ^ 70

def FarSophieResidueMargins (s : ℕ) : Prop :=
  sophieMinus s % farSophieModulus + 5 * 10 ^ 68 < farSophieModulus ∧
    sophiePlus s % farSophieModulus + 5 * 10 ^ 68 < farSophieModulus

private def rowCheck (a b : ℕ) : Bool := decide (
  (a + 1 + farSophieModulus - b) % farSophieModulus + 5 * 10 ^ 68 < farSophieModulus ∧
    (a + 1 + b) % farSophieModulus + 5 * 10 ^ 68 < farSophieModulus)

private def scan (a b : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => rowCheck a b && scan ((4 * a) % farSophieModulus) ((2 * b) % farSophieModulus) k

/-- Starting at `s`, check `count` successive semiexponents with step two. -/
def farSophieResidueWindowCheck (s count : ℕ) : Bool :=
  scan (2 ^ s % farSophieModulus) (2 ^ ((s + 1) / 2) % farSophieModulus) count

private theorem row_check_sound {s : ℕ}
    (h : rowCheck (2 ^ s % farSophieModulus) (2 ^ ((s + 1) / 2) % farSophieModulus) = true) :
    FarSophieResidueMargins s := by
  let a := (2 : ℕ) ^ s % farSophieModulus
  let b := (2 : ℕ) ^ ((s + 1) / 2) % farSophieModulus
  have hPos : 0 < farSophieModulus := by decide +kernel
  have ha : (2 : ℕ) ^ s ≡ a [MOD farSophieModulus] := by
    change 2 ^ s % farSophieModulus = (2 ^ s % farSophieModulus) % farSophieModulus
    rw [Nat.mod_mod]
  have hb : (2 : ℕ) ^ ((s + 1) / 2) ≡ b [MOD farSophieModulus] := by
    change 2 ^ ((s + 1) / 2) % farSophieModulus =
      (2 ^ ((s + 1) / 2) % farSophieModulus) % farSophieModulus
    rw [Nat.mod_mod]
  have hMinus : sophieMinus s ≡ a + 1 + farSophieModulus - b [MOD farSophieModulus] := by
    apply Nat.ModEq.add_right_cancel' b
    calc
      sophieMinus s + b ≡ sophieMinus s + 2 ^ ((s + 1) / 2) [MOD farSophieModulus] :=
        (Nat.ModEq.refl _).add hb.symm
      _ = 2 ^ s + 1 := by rw [sophieMinus, Nat.sub_add_cancel (sophie_shift_le s)]
      _ ≡ a + 1 [MOD farSophieModulus] := ha.add (Nat.ModEq.refl 1)
      _ ≡ a + 1 + farSophieModulus [MOD farSophieModulus] := by
        change (a + 1) % farSophieModulus = (a + 1 + farSophieModulus) % farSophieModulus
        rw [Nat.add_mod_right]
      _ = (a + 1 + farSophieModulus - b) + b := by
        have hbLt : b < farSophieModulus := Nat.mod_lt _ hPos
        exact (Nat.sub_add_cancel (by omega)).symm
  have hPlus : sophiePlus s ≡ a + 1 + b [MOD farSophieModulus] :=
    (ha.add (Nat.ModEq.refl 1)).add hb
  have hMargins := decide_eq_true_eq.mp h
  exact ⟨hMinus.symm ▸ hMargins.1, hPlus.symm ▸ hMargins.2⟩

theorem far_sophie_residue_window_row {s count i : ℕ}
    (hCheck : farSophieResidueWindowCheck s count = true) (hi : i < count) :
    FarSophieResidueMargins (s + 2 * i) := by
  induction count generalizing s i with
  | zero => omega
  | succ count ih =>
    simp only [farSophieResidueWindowCheck, scan, Bool.and_eq_true] at hCheck
    cases i with
    | zero => simpa only [mul_zero, add_zero] using row_check_sound hCheck.1
    | succ i =>
      have hFull : (2 : ℕ) ^ (s + 2) % farSophieModulus =
          (4 * (2 ^ s % farSophieModulus)) % farSophieModulus := by
        rw [Nat.mul_mod_mod, pow_add, Nat.mul_comm (2 ^ s), show (2 : ℕ) ^ 2 = 4 by decide]
      have hMid : (2 : ℕ) ^ ((s + 2 + 1) / 2) % farSophieModulus =
          (2 * (2 ^ ((s + 1) / 2) % farSophieModulus)) % farSophieModulus := by
        rw [show (s + 2 + 1) / 2 = (s + 1) / 2 + 1 by omega, pow_succ, Nat.mul_mod_mod,
          Nat.mul_comm (2 ^ ((s + 1) / 2))]
      have hTail : farSophieResidueWindowCheck (s + 2) count = true := by
        simpa only [farSophieResidueWindowCheck, hFull, hMid] using hCheck.2
      rw [show s + 2 * (i + 1) = s + 2 + 2 * i by omega]
      exact ih hTail (by omega)

#print axioms far_sophie_residue_window_row

end OMA.Erdos1052Z11FarSophieResidueWindow
