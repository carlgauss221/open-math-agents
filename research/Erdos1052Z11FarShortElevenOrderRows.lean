import Erdos1052Z11FarShortElevenOrderRowsData
import Erdos1052Z11NearSixthNestedArithmetic
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenSeedShapes

open private mod_eq_inverse_of_order from Erdos1052Z11NearSixthNestedArithmetic
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

def shortElevenExponentTag (row : ShortElevenOrderRow) (table M : ℕ) : ℕ :=
  (table >>> (6 * (M % row.index))) % 64

private def inverseCheck (row : ShortElevenOrderRow) (j : ℕ) : Bool :=
  let r := row.inverses[j]!
  decide ((11 ^ j * r) % row.index = 1 % row.index ∧
    (shortElevenExponentTag row row.primary r = j + 1 ∨
      shortElevenExponentTag row row.secondary r = j + 1))

private theorem rows_checked : shortElevenIndexRows.all (fun row =>
    decide (2 * row.index < 2 ^ 11) && (List.range 33).all (inverseCheck row)) = true := by
  decide +kernel

/-- The order condition places the exponent in one of the two verified tags. -/
theorem short_eleven_tags_of_order {row : ShortElevenOrderRow} {M j : ℕ}
    (hRow : row ∈ shortElevenIndexRows) (hM : 0 < M) (hj : j ≤ 32)
    (hOrder : 4 * row.index ∣ (2 * 11 ^ j * M - 1) - 1) :
    shortElevenExponentTag row row.primary M = j + 1 ∨
      shortElevenExponentTag row row.secondary M = j + 1 := by
  have hRowChecked := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows_checked row hRow)).2
  obtain ⟨hInverse, hTag⟩ := of_decide_eq_true
    (List.all_eq_true.mp hRowChecked j (List.mem_range.mpr (by omega : j < 33)))
  have hResidue : M % row.index = row.inverses[j]! % row.index :=
    mod_eq_inverse_of_order hM hInverse hOrder
  unfold shortElevenExponentTag at hTag ⊢
  simpa only [hResidue] using hTag

private def seedResidue (q t : ℕ) : ℕ :=
  (1 + squarePower q 11 11 (2 * t)) % q

private def tagCheck (maxPower M : ℕ) (row : ShortElevenOrderRow) (tag : ℕ) : Bool :=
  if tag = 0 ∨ maxPower < tag - 1 then true else
    let q := 2 * 11 ^ (tag - 1) * M - 1
    if 58922351164924629223 ≤ q ∧ q ≤ 10 ^ 34 ∧ (q - 1) % (4 * row.index) = 0 then
      decide (seedResidue q row.index ≠ 0)
    else true

def farShortElevenIndexCheck (maxPower M : ℕ) (row : ShortElevenOrderRow) : Bool :=
  tagCheck maxPower M row (shortElevenExponentTag row row.primary M) &&
    tagCheck maxPower M row (shortElevenExponentTag row row.secondary M)

def farShortElevenMultiplierCheck (maxPower M : ℕ) : Bool :=
  shortElevenIndexRows.all (farShortElevenIndexCheck maxPower M)

theorem far_short_eleven_index_shape_not_dvd {row : ShortElevenOrderRow} {q j M maxPower : ℕ}
    (hRow : row ∈ shortElevenIndexRows)
    (hCheck : farShortElevenIndexCheck maxPower M row = true)
    (hj : j ≤ 32) (hjMax : j ≤ maxPower)
    (hLo : 58922351164924629223 ≤ q) (hHi : q ≤ 10 ^ 34)
    (hOrder : 4 * row.index ∣ q - 1) (hShape : q + 1 = 2 * 11 ^ j * M) :
    ¬ q ∣ 1 + 11 ^ (2 * row.index) := by
  have hM : 0 < M := by
    by_contra! hZero
    rw [show M = 0 by omega, Nat.mul_zero] at hShape
    omega
  have hqEq : q = 2 * 11 ^ j * M - 1 := by omega
  have hTag := short_eleven_tags_of_order hRow hM hj (hqEq ▸ hOrder)
  obtain ⟨hFirst, hSecond⟩ := Bool.and_eq_true_iff.mp hCheck
  have hGood : tagCheck maxPower M row (j + 1) = true :=
    hTag.elim (fun h => h ▸ hFirst) (fun h => h ▸ hSecond)
  unfold tagCheck at hGood
  rw [Nat.add_sub_cancel, if_neg (by omega : ¬ (j + 1 = 0 ∨ maxPower < j)), ← hqEq,
    if_pos ⟨hLo, hHi, Nat.dvd_iff_mod_eq_zero.mp hOrder⟩] at hGood
  have hBits : 2 * row.index < 2 ^ 11 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows_checked row hRow)).1
  have hEq : seedResidue q row.index = (1 + 11 ^ (2 * row.index)) % q :=
    Nat.ModEq.add_left 1 (squarePower_modEq q 11 11 (2 * row.index) hBits)
  exact fun hDiv => (of_decide_eq_true hGood) (hEq.trans (Nat.dvd_iff_mod_eq_zero.mp hDiv))

theorem far_short_eleven_shape_not_dvd_of_multiplier_check {q j M t maxPower : ℕ}
    (hCheck : farShortElevenMultiplierCheck maxPower M = true)
    (ht : t ∈ farShortElevenHalfIndices) (hj : j ≤ 32) (hjMax : j ≤ maxPower)
    (hLo : 58922351164924629223 ≤ q) (hHi : q ≤ 10 ^ 34)
    (hOrder : 4 * t ∣ q - 1) (hShape : q + 1 = 2 * 11 ^ j * M) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  rw [← short_eleven_rows_cover] at ht
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp ht
  exact far_short_eleven_index_shape_not_dvd hRow (List.all_eq_true.mp hCheck row hRow)
    hj hjMax hLo hHi hOrder hShape

#print axioms short_eleven_tags_of_order
#print axioms far_short_eleven_index_shape_not_dvd
#print axioms far_short_eleven_shape_not_dvd_of_multiplier_check

end OMA.Erdos1052Z11FarShortElevenSeedShapes
