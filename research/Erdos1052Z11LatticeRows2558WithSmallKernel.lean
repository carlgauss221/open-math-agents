import Erdos1052Z11TerminalLatticeLimits2558
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11LatticeRows2558WithSmall

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2558 oddPartLimit2558)
open OMA.Erdos1052Z11TerminalLatticeLimits2558
  (smallSuccessorProductLimit2558 terminalProductLimit2558 elevenSeedHighWeight2558)

set_option maxHeartbeats 2000000

/-- A checked row bounds the two weights spent outside the large suppliers
and certifies gaps for the two possible supplier residues. -/
def TerminalLatticeRow2558 (j w u v : ℕ) (l a b : ℤ) : Prop :=
  let H : ℤ := (elevenSeed2558 / 2 ^ w : ℕ)
  let R : ℤ := (elevenSeed2558 % 2 ^ w : ℕ)
  let Q : ℤ := oddPartLimit2558 w
  let V : ℤ := terminalProductLimit2558 w
  let M : ℤ := 11 ^ elevenSeedHighWeight2558 j u v
  let smallCap : ℤ := (10 ^ (45 * j) : ℕ)
  let bound := l * (V + smallCap * Q) + |a| * V + |b| * Q
  let target := (l * H) % M
  0 < elevenSeed2558 % 2 ^ w ∧
    smallSuccessorProductLimit2558 < 2 ^ (4930 - w) * 11 ^ (u + 1) ∧
    oddPartLimit2558 w < 11 ^ (v + 1) ∧
    V < (-H) % M ∧ 0 < l ∧ Int.ModEq M (l * 2 ^ w) a ∧
    Int.ModEq M (l * (-R)) b ∧ bound < target ∧ target + bound < M

instance (j w u v : ℕ) (l a b : ℤ) : Decidable (TerminalLatticeRow2558 j w u v l a b) := by
  unfold TerminalLatticeRow2558
  infer_instance

private theorem not_mod_eq_of_gap {M x target : ℤ} (hPos : 0 < target - x)
    (hSmall : target - x < M) : ¬ Int.ModEq M x target := by
  intro hMod
  exact hSmall.not_ge (Int.le_of_dvd hPos hMod.dvd)

private theorem abs_mul_le_of_nonnegative {a x V : ℤ} (hx : 0 ≤ x) (hBound : x ≤ V) :
    |a * x| ≤ |a| * V := by
  rw [abs_mul, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left hBound (abs_nonneg _)

/-- The signed coefficients convert a supplier congruence to an integer
interval disjoint from its required residue class. -/
theorem terminal_lattice_false_of_checked_row2558 {j w u v t q s : ℕ} {l a b : ℤ}
    (hRow : TerminalLatticeRow2558 j w u v l a b)
    (hq : 0 < q) (hqBound : q ≤ oddPartLimit2558 w)
    (hProduct : t * q ≤ terminalProductLimit2558 w) (hs : s ≤ 10 ^ (45 * j))
    (hCase : (11 ^ elevenSeedHighWeight2558 j u v ∣ elevenSeed2558 / 2 ^ w + t) ∨
      Int.ModEq (11 ^ elevenSeedHighWeight2558 j u v)
        ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) - ((elevenSeed2558 % 2 ^ w : ℕ) : ℤ) * (q : ℤ) +
          (s : ℤ) * (q : ℤ) - (t : ℤ))
        ((elevenSeed2558 / 2 ^ w : ℕ) : ℤ)) : False := by
  let H : ℤ := (elevenSeed2558 / 2 ^ w : ℕ)
  let R : ℤ := (elevenSeed2558 % 2 ^ w : ℕ)
  let A : ℤ := 2 ^ w
  let Q : ℤ := oddPartLimit2558 w
  let V : ℤ := terminalProductLimit2558 w
  let M : ℤ := 11 ^ elevenSeedHighWeight2558 j u v
  let smallCap : ℤ := (10 ^ (45 * j) : ℕ)
  obtain ⟨_, _, _, hNoT, hl, ha, hb, hTargetLo, hTargetHi⟩ := hRow
  change V < (-H) % M at hNoT
  change Int.ModEq M (l * A) a at ha
  change Int.ModEq M (l * (-R)) b at hb
  have htLe : t ≤ terminalProductLimit2558 w := by
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left t (Nat.succ_le_of_lt hq)).trans hProduct
  have htZ : (t : ℤ) ≤ V := by
    dsimp only [V]
    exact_mod_cast htLe
  have hqZ : (q : ℤ) ≤ Q := by
    dsimp only [Q]
    exact_mod_cast hqBound
  rcases hCase with hDvd | hCongruence
  · have hDvdZ : M ∣ H + (t : ℤ) := by
      dsimp only [M, H]
      exact_mod_cast hDvd
    have hZero := Int.modEq_zero_iff_dvd.mpr hDvdZ
    have hSmall : Int.ModEq M (t : ℤ) (-H) :=
      Int.ModEq.add_left_cancel' H (by simpa only [add_neg_cancel] using hZero)
    have hRemainder : Int.ModEq M (t : ℤ) ((-H) % M) :=
      hSmall.trans (Int.mod_modEq (-H) M).symm
    have hM : 0 < M :=
      pow_pos (by decide : (0 : ℤ) < 11) (elevenSeedHighWeight2558 j u v)
    have hRemLt := Int.emod_lt_of_pos (-H) hM
    have htNonneg : 0 ≤ (t : ℤ) := Int.natCast_nonneg t
    exact not_mod_eq_of_gap (by omega) (by omega) hRemainder
  · let tq := (t : ℤ) * (q : ℤ)
    let sq := (s : ℤ) * (q : ℤ)
    let z := a * tq + b * (q : ℤ) + l * sq - l * (t : ℤ)
    let bound := l * (V + smallCap * Q) + |a| * V + |b| * Q
    let target := (l * H) % M
    change bound < target at hTargetLo
    change target + bound < M at hTargetHi
    change Int.ModEq M (A * tq - R * (q : ℤ) + sq - t) H at hCongruence
    have hScaled := hCongruence.mul_left l
    have hExpanded :
        l * (A * tq - R * (q : ℤ) + sq - t) =
          (l * A) * tq + (l * (-R)) * (q : ℤ) + l * sq - l * (t : ℤ) := by ring
    rw [hExpanded] at hScaled
    have hReduced :=
      (((ha.mul_right tq).add (hb.mul_right (q : ℤ))).add_right (l * sq)).sub_right (l * (t : ℤ))
    have hRemainder : Int.ModEq M z target :=
      hReduced.symm.trans (hScaled.trans (Int.mod_modEq (l * H) M).symm)
    have htqZ : tq ≤ V := by
      dsimp only [tq, V]
      exact_mod_cast hProduct
    have hsqZ : sq ≤ smallCap * Q := by
      dsimp only [sq, smallCap, Q]
      exact_mod_cast Nat.mul_le_mul hs hqBound
    have htqNonneg : 0 ≤ tq := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hsqNonneg : 0 ≤ sq := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have haBound := abs_mul_le_of_nonnegative (a := a) htqNonneg htqZ
    have hbBound := abs_mul_le_of_nonnegative (a := b) (Int.natCast_nonneg _) hqZ
    have hsBound := abs_mul_le_of_nonnegative (a := l) hsqNonneg hsqZ
    have htBound := abs_mul_le_of_nonnegative (a := l) (Int.natCast_nonneg _) htZ
    rw [abs_of_nonneg hl.le] at hsBound htBound
    have hzBound : |z| ≤ bound := calc
      _ ≤ |a * tq + b * (q : ℤ) + l * sq| + |l * (t : ℤ)| := by
        dsimp only [z]
        rw [sub_eq_add_neg, ← abs_neg (l * (t : ℤ))]
        exact abs_add_le _ _
      _ ≤ (|a * tq + b * (q : ℤ)| + |l * sq|) + |l * (t : ℤ)| :=
        Int.add_le_add_right (abs_add_le (a * tq + b * (q : ℤ)) (l * sq)) _
      _ ≤ ((|a * tq| + |b * (q : ℤ)|) + |l * sq|) + |l * (t : ℤ)| :=
        Int.add_le_add_right (Int.add_le_add_right (abs_add_le (a * tq) (b * (q : ℤ))) _) _
      _ ≤ ((|a| * V + |b| * Q) + l * (smallCap * Q)) + l * V :=
        add_le_add (add_le_add (add_le_add haBound hbBound) hsBound) htBound
      _ = bound := by dsimp only [bound]; ring
    obtain ⟨hLo, hHi⟩ := abs_le.mp hzBound
    exact not_mod_eq_of_gap (by omega) (by omega) hRemainder

#print axioms terminal_lattice_false_of_checked_row2558

end OMA.Erdos1052Z11LatticeRows2558WithSmall
