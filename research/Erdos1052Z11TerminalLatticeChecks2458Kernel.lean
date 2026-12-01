import Erdos1052Z11OddPartBoundsAt2458And2558
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11TerminalLatticeChecks2458

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)

set_option maxHeartbeats 2000000

def terminalLatticeBound2458 (w : ℕ) : ℕ :=
  4 * elevenSeed2458 / (2 ^ w) ^ 2 + oddPartLimit2458 w

def terminalLatticeModulus2458 : ℤ := 11 ^ 344

/-- The two supplier alternatives are excluded by a lower residue and a
pair of bounded signed residues. -/
def TerminalLatticeRow2458 (w : ℕ) (l a b : ℤ) : Prop :=
  let H : ℤ := (elevenSeed2458 / 2 ^ w : ℕ)
  let R : ℤ := (elevenSeed2458 % 2 ^ w : ℕ)
  let V : ℤ := terminalLatticeBound2458 w
  let M : ℤ := terminalLatticeModulus2458
  let bound := (|a| + |b| + l) * V
  let target := (l * H) % M
  0 < elevenSeed2458 % 2 ^ w ∧ oddPartLimit2458 w < 11 ^ 106 ∧
    V < (-H) % M ∧ 0 < l ∧ Int.ModEq M (l * 2 ^ w) a ∧
    Int.ModEq M (l * (1 - R)) b ∧ bound < target ∧ target + bound < M

instance (w : ℕ) (l a b : ℤ) : Decidable (TerminalLatticeRow2458 w l a b) := by
  unfold TerminalLatticeRow2458
  infer_instance

private theorem not_mod_eq_of_gap {M x target : ℤ} (hPos : 0 < target - x)
    (hSmall : target - x < M) : ¬ Int.ModEq M x target := by
  intro hMod
  exact hSmall.not_ge (Int.le_of_dvd hPos hMod.dvd)

private theorem abs_mul_le_of_nonnegative {a x V : ℤ} (hx : 0 ≤ x) (hBound : x ≤ V) :
    |a * x| ≤ |a| * V := by
  rw [abs_mul, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left hBound (abs_nonneg _)

/-- Soundness of a row is independent of how the three signed integers
were found. -/
theorem terminal_lattice_false_of_checked_row2458 {w t q : ℕ} {l a b : ℤ}
    (hRow : TerminalLatticeRow2458 w l a b) (ht : 0 < t) (hq : 0 < q)
    (hProduct : t * q ≤ terminalLatticeBound2458 w)
    (hCase : (11 ^ 344 ∣ elevenSeed2458 / 2 ^ w + t) ∨
      Int.ModEq (11 ^ 344)
        ((2 ^ w : ℤ) * (t * q) + (1 - ((elevenSeed2458 % 2 ^ w : ℕ) : ℤ)) * q - t)
        ((elevenSeed2458 / 2 ^ w : ℕ) : ℤ)) : False := by
  let H : ℤ := (elevenSeed2458 / 2 ^ w : ℕ)
  let R : ℤ := (elevenSeed2458 % 2 ^ w : ℕ)
  let A : ℤ := 2 ^ w
  let V : ℤ := terminalLatticeBound2458 w
  let M : ℤ := terminalLatticeModulus2458
  obtain ⟨_, _, hNoT, hl, ha, hb, hTargetLo, hTargetHi⟩ := hRow
  change V < (-H) % M at hNoT
  change Int.ModEq M (l * A) a at ha
  change Int.ModEq M (l * (1 - R)) b at hb
  have htLe : t ≤ terminalLatticeBound2458 w := by
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left t (Nat.succ_le_of_lt hq)).trans hProduct
  have hqLe : q ≤ terminalLatticeBound2458 w := by
    simpa only [Nat.one_mul] using
      (Nat.mul_le_mul_right q (Nat.succ_le_of_lt ht)).trans hProduct
  have htZ : (t : ℤ) ≤ V := by
    dsimp only [V]
    exact_mod_cast htLe
  have hqZ : (q : ℤ) ≤ V := by
    dsimp only [V]
    exact_mod_cast hqLe
  rcases hCase with hDvd | hCongruence
  · have hDvdZ : M ∣ H + (t : ℤ) := by
      dsimp only [M, H, terminalLatticeModulus2458]
      exact_mod_cast hDvd
    have hZero := Int.modEq_zero_iff_dvd.mpr hDvdZ
    have hSmall : Int.ModEq M (t : ℤ) (-H) :=
      Int.ModEq.add_left_cancel' H (by simpa only [add_neg_cancel] using hZero)
    have hRemainder : Int.ModEq M (t : ℤ) ((-H) % M) :=
      hSmall.trans (Int.mod_modEq (-H) M).symm
    have hM : 0 < M := pow_pos (by decide : (0 : ℤ) < 11) 344
    have hRemLt := Int.emod_lt_of_pos (-H) hM
    have htNonneg : 0 ≤ (t : ℤ) := Int.natCast_nonneg t
    exact not_mod_eq_of_gap (by omega) (by omega) hRemainder
  · let v : ℤ := (t : ℤ) * q
    let z := a * v + b * (q : ℤ) - l * (t : ℤ)
    let bound := (|a| + |b| + l) * V
    let target := (l * H) % M
    change bound < target at hTargetLo
    change target + bound < M at hTargetHi
    change Int.ModEq M (A * v + (1 - R) * (q : ℤ) - t) H at hCongruence
    have hScaled := hCongruence.mul_left l
    have hExpanded :
        l * (A * v + (1 - R) * (q : ℤ) - t) =
          (l * A) * v + (l * (1 - R)) * (q : ℤ) - l * (t : ℤ) := by ring
    rw [hExpanded] at hScaled
    have hReduced := ((ha.mul_right v).add (hb.mul_right (q : ℤ))).sub_right (l * (t : ℤ))
    have hRemainder : Int.ModEq M z target :=
      hReduced.symm.trans (hScaled.trans (Int.mod_modEq (l * H) M).symm)
    have hvZ : v ≤ V := by
      dsimp only [v, V]
      exact_mod_cast hProduct
    have hvNonneg : 0 ≤ v := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have haBound := abs_mul_le_of_nonnegative (a := a) hvNonneg hvZ
    have hbBound := abs_mul_le_of_nonnegative (a := b) (Int.natCast_nonneg _) hqZ
    have htBound := abs_mul_le_of_nonnegative (a := l) (Int.natCast_nonneg _) htZ
    rw [abs_of_nonneg hl.le] at htBound
    have hzBound : |z| ≤ bound := calc
      _ ≤ |a * v + b * (q : ℤ)| + |l * (t : ℤ)| := by
        dsimp only [z]
        rw [sub_eq_add_neg, ← abs_neg (l * (t : ℤ))]
        exact abs_add_le _ _
      _ ≤ (|a * v| + |b * (q : ℤ)|) + |l * (t : ℤ)| :=
        Int.add_le_add_right (abs_add_le (a * v) (b * (q : ℤ))) (|l * (t : ℤ)|)
      _ ≤ (|a| * V + |b| * V) + l * V := add_le_add (add_le_add haBound hbBound) htBound
      _ = bound := by dsimp only [bound]; ring
    obtain ⟨hLo, hHi⟩ := abs_le.mp hzBound
    exact not_mod_eq_of_gap (by omega) (by omega) hRemainder

#print axioms terminal_lattice_false_of_checked_row2458

end OMA.Erdos1052Z11TerminalLatticeChecks2458
