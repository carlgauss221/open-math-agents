import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NineTwoElevenAsymCongruenceSupport

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

structure Row where
  start : ℕ
  last : ℕ
  q : ℕ
  r : ℕ

private def checkRow (xCap yCap modulus : ℕ) (row : Row) : Bool :=
  decide (row.start ≤ row.last ∧ 0 < row.q ∧ 0 < row.r ∧
    row.q * yCap + 2 ^ (row.last - row.start) * row.r * xCap < modulus ∧
    (row.q * ((2 : ℕ) ^ row.start % modulus) + row.r) % modulus = 0)

private def checkRows (xCap yCap modulus stop : ℕ) : ℕ → List Row → Bool
  | first, [] => decide (first = stop)
  | first, row :: rows =>
    decide (row.start = first) &&
      (checkRow xCap yCap modulus row && checkRows xCap yCap modulus stop (row.last + 1) rows)

/-- The rows cover the exponent interval and certify the size bound for their band. -/
def checkBand (K c lo hi first stop : ℕ) (rows : List Row) : Bool :=
  let xCap := 244 * 2 ^ c
  checkRows xCap ((xCap + 1) / 11 ^ lo) (11 ^ (K - 2 - hi)) stop first rows

private theorem row_of_checked_rows {xCap yCap modulus stop first w : ℕ} {rows : List Row}
    (hCheck : checkRows xCap yCap modulus stop first rows = true)
    (hLo : first ≤ w) (hHi : w < stop) :
    ∃ row, row.start ≤ w ∧ w ≤ row.last ∧ checkRow xCap yCap modulus row = true := by
  induction rows generalizing first with
  | nil =>
    have hEnd : first = stop := of_decide_eq_true hCheck
    omega
  | cons row rows ih =>
    rw [checkRows] at hCheck
    obtain ⟨hStart, hRest⟩ := Bool.and_eq_true_iff.mp hCheck
    obtain ⟨hRow, hTail⟩ := Bool.and_eq_true_iff.mp hRest
    have hFirst : row.start = first := of_decide_eq_true hStart
    by_cases hEnd : w ≤ row.last
    · exact ⟨row, hFirst.symm ▸ hLo, hEnd, hRow⟩
    · exact ih hTail (by omega)

private theorem no_congruence_of_checked_row {xCap yCap modulus w x y : ℕ} {row : Row}
    (hRow : checkRow xCap yCap modulus row = true)
    (hLo : row.start ≤ w) (hHi : w ≤ row.last)
    (hxPos : 0 < x) (hxCap : x ≤ xCap) (hyPos : 0 < y) (hyCap : y ≤ yCap)
    (hMod : x * (2 : ℕ) ^ w ≡ y [MOD modulus]) : False := by
  let delta := w - row.start
  have hIndex : w = row.start + delta := (Nat.add_sub_of_le hLo).symm
  have hd : delta ≤ row.last - row.start := Nat.sub_le_sub_right hHi _
  obtain ⟨_, hq, hr, hSize, hResidue⟩ := of_decide_eq_true hRow
  have hPower : ((2 : ℕ) ^ row.start % modulus) ≡ (2 : ℕ) ^ row.start [MOD modulus] :=
    Nat.mod_modEq _ _
  have hResidueCong : row.q * ((2 : ℕ) ^ row.start % modulus) + row.r ≡ 0 [MOD modulus] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hResidue)
  have hBase : modulus ∣ row.q * (2 : ℕ) ^ row.start + row.r :=
    Nat.modEq_zero_iff_dvd.mp (((hPower.symm.mul_left row.q).add_right row.r).trans hResidueCong)
  have hShift : modulus ∣ row.q * (2 : ℕ) ^ w + 2 ^ delta * row.r := by
    have hFactor : row.q * (2 : ℕ) ^ w + 2 ^ delta * row.r =
        2 ^ delta * (row.q * (2 : ℕ) ^ row.start + row.r) := by
      rw [hIndex, pow_add, Nat.mul_add]
      exact congrArg (fun t => t + 2 ^ delta * row.r)
        ((Nat.mul_assoc row.q (2 ^ row.start) (2 ^ delta)).symm.trans (Nat.mul_comm _ _))
    rw [hFactor]
    exact hBase.mul_left _
  have hScaled := (Nat.modEq_zero_iff_dvd.mpr hShift).mul_right x
  have hReorder : (row.q * (2 : ℕ) ^ w + 2 ^ delta * row.r) * x =
      row.q * (x * (2 : ℕ) ^ w) + 2 ^ delta * row.r * x := by
    rw [Nat.add_mul]
    exact congrArg (fun t => t + 2 ^ delta * row.r * x)
      ((Nat.mul_assoc row.q (2 ^ w) x).trans (congrArg (row.q * ·) (Nat.mul_comm _ _)))
  rw [hReorder, Nat.zero_mul] at hScaled
  have hDvd : modulus ∣ row.q * y + 2 ^ delta * row.r * x := Nat.modEq_zero_iff_dvd.mp
    (((hMod.mul_left row.q).add_right (2 ^ delta * row.r * x)).symm.trans hScaled)
  have hPos : 0 < row.q * y + 2 ^ delta * row.r * x := by
    simpa only [Nat.zero_add] using Nat.add_lt_add (Nat.mul_pos hq hyPos)
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hr) hxPos)
  have hSum : row.q * y + 2 ^ delta * row.r * x ≤
      row.q * yCap + 2 ^ (row.last - row.start) * row.r * xCap :=
    Nat.add_le_add (Nat.mul_le_mul_left _ hyCap)
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two hd)) hxCap)
  exact (hSum.trans_lt hSize).not_ge (Nat.le_of_dvd hPos hDvd)

/-- A checked band excludes the congruence at every index in the band. -/
theorem no_congruence_of_checked_band {K c lo hi first stop : ℕ} {rows : List Row} {l w x y : ℕ}
    (hCheck : checkBand K c lo hi first stop rows = true)
    (hlLo : lo ≤ l) (hlHi : l ≤ hi) (hLo : first ≤ w) (hHi : w < stop)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ c)
    (hyPos : 0 < y) (hyCap : y ≤ (244 * 2 ^ c + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ y [MOD 11 ^ (K - 2 - l)]) : False := by
  let modulus : ℕ := 11 ^ (K - 2 - hi)
  let xCap : ℕ := 244 * 2 ^ c
  let yCap : ℕ := (xCap + 1) / 11 ^ lo
  change checkRows xCap yCap modulus stop first rows = true at hCheck
  obtain ⟨row, hStart, hLast, hRow⟩ := row_of_checked_rows hCheck hLo hHi
  have hDvd : modulus ∣ (11 : ℕ) ^ (K - 2 - l) :=
    pow_dvd_pow 11 (Nat.sub_le_sub_left hlHi _)
  have hyBand : y ≤ yCap := hyCap.trans
    (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hlLo)
      (Nat.pow_pos (by decide : 0 < (11 : ℕ))))
  exact no_congruence_of_checked_row hRow hStart hLast hxPos hxCap hyPos hyBand
    (Nat.ModEq.of_dvd hDvd hMod)

#print axioms no_congruence_of_checked_band

end OMA.Erdos1052Z11NineTwoElevenAsymCongruenceSupport
