import Erdos1052Z11ElevenTerminalOddPart
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TerminalOddPartTight

open private complement_le_of_dvd_add from Erdos1052Z11ElevenTerminalOddPart

/-- A larger supplier bounds the odd part by the least positive residue
correction, with coefficient 151/100 for r at least 76. -/
theorem terminal_odd_part_le_tight {M r y Y d k q : ℕ}
    (hM : 0 < M) (hr : 76 ≤ r) (hk : 2 ≤ k) (hy : y + 1 = k * r)
    (hY : Y = y * d) (hq : r + 1 = M * q) (hResidue : 0 < Y % M) :
    q ≤ (151 * Y / (100 * (M - Y % M)) + 1) / M := by
  let c := d * (k + 1)
  have hDvd : M ∣ Y + c := by
    refine ⟨d * k * q, ?_⟩
    calc
      Y + c = d * (y + 1) + d * k := by dsimp only [c]; rw [hY]; ring
      _ = d * (k * r) + d * k := by rw [hy]
      _ = d * k * (r + 1) := by ring
      _ = M * (d * k * q) := by rw [hq]; ring
  have hCorrection := complement_le_of_dvd_add hResidue hDvd
  have hScale : 100 * (r + 1) ≤ 51 * y := by
    have hOrder := Nat.mul_le_mul_right r hk
    omega
  have hProduct : r * c = Y + d * (r + 1) := by
    calc
      r * c = d * (k * r) + d * r := by dsimp only [c]; ring
      _ = Y + d * (r + 1) := by rw [← hy, hY]; ring
  have hCap : 100 * (r * c) ≤ 151 * Y := by
    calc
      100 * (r * c) = 100 * Y + d * (100 * (r + 1)) := by rw [hProduct]; ring
      _ ≤ 100 * Y + d * (51 * y) := Nat.add_le_add_left (Nat.mul_le_mul_left d hScale) _
      _ = 151 * Y := by rw [hY]; ring
  have hPositive : 0 < 100 * (M - Y % M) :=
    Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (Nat.mod_lt Y hM))
  have hrBound : r ≤ 151 * Y / (100 * (M - Y % M)) := by
    apply (Nat.le_div_iff_mul_le hPositive).2
    calc
      r * (100 * (M - Y % M)) = 100 * (r * (M - Y % M)) := by ring
      _ ≤ 100 * (r * c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hCorrection)
      _ ≤ 151 * Y := hCap
  apply (Nat.le_div_iff_mul_le hM).2
  rw [Nat.mul_comm q M, ← hq]
  exact Nat.succ_le_succ hrBound

#print axioms terminal_odd_part_le_tight

end OMA.Erdos1052Z11TerminalOddPartTight
