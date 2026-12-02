import Erdos1052Z11LatticeRows2558NoSmallFirst
import Erdos1052Z11LatticeRows2558NoSmallMiddle
import Erdos1052Z11LatticeRows2558NoSmallLast
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11LatticeRows2558NoSmall

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2558 oddPartLimit2558)
open OMA.Erdos1052Z11TerminalLatticeLimits2558
  (smallSuccessorProductLimit2558 terminalProductLimit2558 elevenSeedHighWeight2558)

set_option maxHeartbeats 2000000

private theorem checked_row_of_index {rows : List NoSmallLatticeRow2558} {start count w : ℕ}
    (hAll : rows.all checkNoSmallLatticeRow2558 = true)
    (hIndices : rows.map NoSmallLatticeRow2558.w = List.range' start count)
    (hLo : start ≤ w) (hHi : w < start + count) :
    ∃ row : NoSmallLatticeRow2558, row.w = w ∧ checkNoSmallLatticeRow2558 row = true := by
  have hWeight : w ∈ List.range' start count := List.mem_range'_1.mpr ⟨hLo, hHi⟩
  obtain ⟨row, hRow, hKey⟩ := List.mem_map.mp (hIndices.symm ▸ hWeight)
  exact ⟨row, hKey, List.all_eq_true.mp hAll row hRow⟩

private theorem checked_lattice_row_at_2558_no_small {w : ℕ} (hLo : 4067 ≤ w) (hHi : w ≤ 4389) :
    ∃ row : NoSmallLatticeRow2558, row.w = w ∧ checkNoSmallLatticeRow2558 row = true := by
  by_cases hFirst : w < 4117
  · exact checked_row_of_index no_small_lattice_rows_first_checked2558
      no_small_lattice_rows_first_indices2558 hLo hFirst
  by_cases hMiddle : w < 4167
  · exact checked_row_of_index no_small_lattice_rows_middle_checked2558
      no_small_lattice_rows_middle_indices2558 (Nat.le_of_not_gt hFirst) hMiddle
  exact checked_row_of_index no_small_lattice_rows_last_checked2558
    no_small_lattice_rows_last_indices2558 (Nat.le_of_not_gt hMiddle) (Nat.lt_succ_of_le hHi)

private theorem valid_band_of_checked_partition {row : NoSmallLatticeRow2558}
    {bands : List NoSmallLatticeBand2558} {lower q : ℕ}
    (hChecked : checkNoSmallLatticeBands2558 row lower bands = true)
    (hLo : lower ≤ q) (hHi : q ≤ oddPartLimit2558 row.w) :
    ∃ band : NoSmallLatticeBand2558,
      band.lo ≤ q ∧ q ≤ band.hi ∧ NoSmallLatticeBandValid2558 row band := by
  induction bands generalizing lower with
  | nil =>
    have hEnd : lower = oddPartLimit2558 row.w + 1 := of_decide_eq_true hChecked
    omega
  | cons band rest ih =>
    simp only [checkNoSmallLatticeBands2558, Bool.and_eq_true] at hChecked
    have hHead : band.lo = lower ∧ NoSmallLatticeBandValid2558 row band :=
      of_decide_eq_true hChecked.1
    by_cases hBandHi : q ≤ band.hi
    · exact ⟨band, hHead.1.symm ▸ hLo, hBandHi, hHead.2⟩
    · exact ih hChecked.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hBandHi))

private theorem not_mod_eq_of_gap {M x target : ℤ} (hPos : 0 < target - x)
    (hSmall : target - x < M) : ¬ Int.ModEq M x target := by
  intro hMod
  exact hSmall.not_ge (Int.le_of_dvd hPos hMod.dvd)

private theorem abs_mul_le_of_nonnegative {a x V : ℤ} (hx : 0 ≤ x) (hBound : x ≤ V) :
    |a * x| ≤ |a| * V := by
  rw [abs_mul, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left hBound (abs_nonneg _)

private theorem terminal_lattice_false_of_checked_row2558_no_small
    {row : NoSmallLatticeRow2558} {t q : ℕ}
    (hBounds : NoSmallLatticeBoundsValid2558 row)
    (hPartition : checkNoSmallLatticeBands2558 row 1 row.bands = true)
    (hq : 0 < q) (hqBound : q ≤ oddPartLimit2558 row.w)
    (hProduct : t * q ≤ terminalProductLimit2558 row.w)
    (hCase : (11 ^ elevenSeedHighWeight2558 0 row.u row.v ∣ elevenSeed2558 / 2 ^ row.w + t) ∨
      Int.ModEq (11 ^ elevenSeedHighWeight2558 0 row.u row.v)
        ((2 ^ row.w : ℤ) * ((t : ℤ) * (q : ℤ)) -
          ((elevenSeed2558 % 2 ^ row.w : ℕ) : ℤ) * (q : ℤ) +
          (q : ℤ) - (t : ℤ))
        ((elevenSeed2558 / 2 ^ row.w : ℕ) : ℤ)) : False := by
  let H : ℤ := (elevenSeed2558 / 2 ^ row.w : ℕ)
  let R : ℤ := (elevenSeed2558 % 2 ^ row.w : ℕ)
  let A : ℤ := 2 ^ row.w
  let V : ℤ := terminalProductLimit2558 row.w
  let M : ℤ := 11 ^ elevenSeedHighWeight2558 0 row.u row.v
  obtain ⟨_, _, _, hNoT⟩ := hBounds
  change V < (-H) % M at hNoT
  rcases hCase with hDvd | hCongruence
  · have htLe : t ≤ terminalProductLimit2558 row.w := by
      simpa only [Nat.mul_one] using
        (Nat.mul_le_mul_left t (Nat.succ_le_of_lt hq)).trans hProduct
    have htZ : (t : ℤ) ≤ V := by
      dsimp only [V]
      exact_mod_cast htLe
    have hDvdZ : M ∣ H + (t : ℤ) := by
      dsimp only [M, H]
      exact_mod_cast hDvd
    have hZero := Int.modEq_zero_iff_dvd.mpr hDvdZ
    have hSmall : Int.ModEq M (t : ℤ) (-H) :=
      Int.ModEq.add_left_cancel' H (by simpa only [add_neg_cancel] using hZero)
    have hRemainder : Int.ModEq M (t : ℤ) ((-H) % M) :=
      hSmall.trans (Int.mod_modEq (-H) M).symm
    have hM : 0 < M :=
      pow_pos (by decide : (0 : ℤ) < 11) (elevenSeedHighWeight2558 0 row.u row.v)
    have hRemLt := Int.emod_lt_of_pos (-H) hM
    have htNonneg : 0 ≤ (t : ℤ) := Int.natCast_nonneg t
    exact not_mod_eq_of_gap (by omega) (by omega) hRemainder
  · obtain ⟨band, hqLo, hqHi, hBand⟩ :=
      valid_band_of_checked_partition hPartition (Nat.succ_le_of_lt hq) hqBound
    obtain ⟨hloPos, _, hl, ha, hb, hTargetLo, hTargetHi⟩ := hBand
    let T : ℤ := (terminalProductLimit2558 row.w / band.lo : ℕ)
    let Q : ℤ := band.hi
    let tq := (t : ℤ) * (q : ℤ)
    let z := band.a * tq + band.b * (q : ℤ) - band.l * (t : ℤ)
    let bound := band.l * T + |band.a| * V + |band.b| * Q
    let target := (band.l * H) % M
    change bound < target at hTargetLo
    change target + bound < M at hTargetHi
    change Int.ModEq M (band.l * A) band.a at ha
    change Int.ModEq M (band.l * (1 - R)) band.b at hb
    change Int.ModEq M (A * tq - R * (q : ℤ) + (q : ℤ) - t) H at hCongruence
    have hScaled := hCongruence.mul_left band.l
    have hExpanded : band.l * (A * tq - R * (q : ℤ) + (q : ℤ) - t) =
        (band.l * A) * tq + (band.l * (1 - R)) * (q : ℤ) - band.l * (t : ℤ) := by ring
    rw [hExpanded] at hScaled
    have hReduced := ((ha.mul_right tq).add (hb.mul_right (q : ℤ))).sub_right (band.l * (t : ℤ))
    have hRemainder : Int.ModEq M z target :=
      hReduced.symm.trans (hScaled.trans (Int.mod_modEq (band.l * H) M).symm)
    have htLe : t ≤ terminalProductLimit2558 row.w / band.lo :=
      (Nat.le_div_iff_mul_le hloPos).mpr ((Nat.mul_le_mul_left t hqLo).trans hProduct)
    have htZ : (t : ℤ) ≤ T := by
      dsimp only [T]
      exact_mod_cast htLe
    have hqZ : (q : ℤ) ≤ Q := by
      dsimp only [Q]
      exact_mod_cast hqHi
    have htqZ : tq ≤ V := by
      dsimp only [tq, V]
      exact_mod_cast hProduct
    have htqNonneg : 0 ≤ tq := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have haBound := abs_mul_le_of_nonnegative (a := band.a) htqNonneg htqZ
    have hbBound := abs_mul_le_of_nonnegative (a := band.b) (Int.natCast_nonneg _) hqZ
    have htBound := abs_mul_le_of_nonnegative (a := band.l) (Int.natCast_nonneg _) htZ
    rw [abs_of_nonneg hl.le] at htBound
    have hzBound : |z| ≤ bound := calc
      _ ≤ |band.a * tq + band.b * (q : ℤ)| + |band.l * (t : ℤ)| := by
        dsimp only [z]
        rw [sub_eq_add_neg, ← abs_neg (band.l * (t : ℤ))]
        exact abs_add_le _ _
      _ ≤ (|band.a * tq| + |band.b * (q : ℤ)|) + |band.l * (t : ℤ)| :=
        Int.add_le_add_right (abs_add_le (band.a * tq) (band.b * (q : ℤ))) _
      _ ≤ (|band.a| * V + |band.b| * Q) + band.l * T :=
        add_le_add (add_le_add haBound hbBound) htBound
      _ = bound := by dsimp only [bound]; ring
    obtain ⟨hLo, hHi⟩ := abs_le.mp hzBound
    exact not_mod_eq_of_gap (by omega) (by omega) hRemainder

/-- The checked bounds and residue exclusion when the eleven seed has no small factors. -/
theorem terminal_lattice_no_small_at_2558 {w : ℕ} (hLo : 4067 ≤ w) (hHi : w ≤ 4389) :
    ∃ u v : ℕ, 0 < elevenSeed2558 % 2 ^ w ∧
      smallSuccessorProductLimit2558 < 2 ^ (4930 - w) * 11 ^ (u + 1) ∧
      oddPartLimit2558 w < 11 ^ (v + 1) ∧
      (∀ {t q : ℕ}, 0 < t → 0 < q → q ≤ oddPartLimit2558 w →
        t * q ≤ terminalProductLimit2558 w →
        ((11 ^ elevenSeedHighWeight2558 0 u v ∣ elevenSeed2558 / 2 ^ w + t) ∨
          Int.ModEq (11 ^ elevenSeedHighWeight2558 0 u v)
            ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) - ((elevenSeed2558 % 2 ^ w : ℕ) : ℤ) * (q : ℤ) +
              (q : ℤ) - (t : ℤ))
            ((elevenSeed2558 / 2 ^ w : ℕ) : ℤ)) → False) := by
  obtain ⟨row, rfl, hRow⟩ := checked_lattice_row_at_2558_no_small hLo hHi
  simp only [checkNoSmallLatticeRow2558, Bool.and_eq_true] at hRow
  have hBounds : NoSmallLatticeBoundsValid2558 row := of_decide_eq_true hRow.1
  refine ⟨row.u, row.v, hBounds.1, hBounds.2.1, hBounds.2.2.1, ?_⟩
  intro t q _ hq hqBound hProduct hCase
  exact terminal_lattice_false_of_checked_row2558_no_small
    hBounds hRow.2 hq hqBound hProduct hCase

#print axioms terminal_lattice_no_small_at_2558

end OMA.Erdos1052Z11LatticeRows2558NoSmall
