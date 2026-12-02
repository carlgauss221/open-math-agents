import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11ElevenCofactorResidueBounds

/-- An upper bound for the correction in the normalized eleven seed. -/
def elevenCofactorCorrection (s : ℕ) : ℕ := 2 * (122 * s + 1) * 10 ^ 697 + s

theorem elevenCofactorCorrection_mono : Monotone elevenCofactorCorrection := by
  intro a b h
  unfold elevenCofactorCorrection
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.mul_le_mul_left 122 h) 1))) h

/-- A large nonseed with successor divisible by a binary power must
absorb the positive cofactor correction in the congruence. -/
theorem eleven_cofactor_impossible_of_residue {e m s y r k cap : ℕ}
    (hs : 0 < s) (hsCap : s ≤ cap) (hY : s * y = (1 + 11 ^ e) / 122)
    (hLink : y + 1 = r * k) (hPower : m ∣ r + 1)
    (hK : s * (k + 1) ≤ elevenCofactorCorrection s)
    (hResidue : ((1 + 11 ^ e) / 122) % m + elevenCofactorCorrection cap < m) : False := by
  let D := s * (k + 1)
  have hDPos : 0 < D := Nat.mul_pos hs (Nat.succ_pos k)
  have hTiny : ((1 + 11 ^ e) / 122) % m + D < m :=
    (Nat.add_le_add_left (hK.trans (elevenCofactorCorrection_mono hsCap)) _).trans_lt hResidue
  have hEq : (1 + 11 ^ e) / 122 + D = (s * k) * (r + 1) := by
    rw [← hY]
    dsimp only [D]
    calc
      s * y + s * (k + 1) = s * ((y + 1) + k) := by ring
      _ = _ := by rw [hLink]; ring
  have hZero : ((1 + 11 ^ e) / 122 + D) % m = 0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    rw [hEq]
    exact hPower.mul_left (s * k)
  have hDLt : D < m := (Nat.le_add_left D _).trans_lt hTiny
  rw [Nat.add_mod, Nat.mod_eq_of_lt hDLt, Nat.mod_eq_of_lt hTiny] at hZero
  exact (ne_of_gt (lt_of_lt_of_le hDPos (Nat.le_add_left _ _))) hZero

#print axioms eleven_cofactor_impossible_of_residue

end OMA.Erdos1052Z11ElevenCofactorResidueBounds
