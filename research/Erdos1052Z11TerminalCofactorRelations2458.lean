import Erdos1052Z11OddPartBoundsAt2458And2558
import Erdos1052Z11ElevenTerminalOddPart

namespace OMA.Erdos1052Z11TerminalCofactorRelations2458

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)

set_option exponentiation.threshold 344

/-- The terminal link gives a small positive product of the odd part and
the correction quotient, and a congruence for either high seed valuation. -/
theorem terminal_cofactor_relations_at_2458 {w r y d q : ℕ}
    (hr : 2 ≤ r) (hr11 : ¬ 11 ∣ r) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hSuccessor : r + 1 = 2 ^ w * q)
    (hResidue : 0 < elevenSeed2458 % (2 ^ w)) :
    ∃ t : ℕ, 0 < t ∧ 0 < q ∧ q ≤ oddPartLimit2458 w ∧
      t * q ≤ 4 * elevenSeed2458 / (2 ^ w) ^ 2 + oddPartLimit2458 w ∧
      (11 ^ 344 ∣ y + 1 → 11 ^ 344 ∣ elevenSeed2458 / (2 ^ w) + t) ∧
      (11 ^ 344 ∣ d + 1 → Int.ModEq (11 ^ 344)
        ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) +
          (1 - ((elevenSeed2458 % (2 ^ w) : ℕ) : ℤ)) * (q : ℤ) - (t : ℤ))
        ((elevenSeed2458 / (2 ^ w) : ℕ) : ℤ)) := by
  let A : ℕ := 2 ^ w
  let Y := elevenSeed2458
  let H := Y / A
  let R := Y % A
  have hAPos : 0 < A := Nat.pow_pos (by decide)
  have hDiv : A * H + R = Y := Nat.div_add_mod Y A
  obtain ⟨k, hkRaw⟩ := hLink
  have hkEq : y + 1 = k * r := by simpa only [Nat.mul_comm] using hkRaw
  have hk : 2 ≤ k := by
    by_contra! hkSmall
    have hkLe : k * r ≤ r := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right r (show k ≤ 1 by omega)
    omega
  let c := d * (k + 1)
  have hYCorrection : Y + c = A * (q * d * k) := calc
    Y + c = d * (y + 1) + d * k := by dsimp only [Y, c]; rw [hProduct]; ring
    _ = d * (k * r) + d * k := by rw [hkEq]
    _ = d * k * (r + 1) := by ring
    _ = A * (q * d * k) := by rw [hSuccessor]; change d * k * (A * q) = _; ring
  have hCorrectionDvd : A ∣ R + c := by
    apply (Nat.dvd_add_right (Nat.dvd_mul_right A H)).mp
    rw [← Nat.add_assoc, hDiv]
    exact ⟨q * d * k, hYCorrection⟩
  let t := (R + c) / A
  have hT : A * t = R + c := Nat.mul_div_cancel' hCorrectionDvd
  have hIdentity : H + t = q * d * k := Nat.eq_of_mul_eq_mul_left hAPos (calc
    A * (H + t) = A * H + (R + c) := by rw [Nat.mul_add, hT]
    _ = Y + c := by rw [← Nat.add_assoc, hDiv]
    _ = A * (q * d * k) := hYCorrection)
  have htPos : 0 < t := by
    have hRPos : 0 < R := hResidue
    apply Nat.pos_of_ne_zero
    intro htZero
    rw [htZero, Nat.mul_zero] at hT
    omega
  have hqPos : 0 < q := Nat.pos_of_ne_zero fun hqZero =>
    Nat.succ_ne_zero r (by simpa only [hqZero, Nat.mul_zero] using hSuccessor)
  have hqBound : q ≤ oddPartLimit2458 w :=
    terminal_odd_part_le hAPos hr hk hkEq hProduct hSuccessor hResidue
  have hcBound : r * c ≤ 2 * Y := calc
    r * c = d * (k * r) + d * r := by dsimp only [c]; ring
    _ = Y + d * (r + 1) := by rw [← hkEq, show Y = y * d from hProduct]; ring
    _ ≤ Y + d * y := Nat.add_le_add_left (Nat.mul_le_mul_left d (Nat.succ_le_of_lt hOrder)) _
    _ = 2 * Y := by rw [show Y = y * d from hProduct]; ring
  have hAq : A * q ≤ 2 * r := by
    change r + 1 = A * q at hSuccessor
    rw [← hSuccessor]
    omega
  have hR : R ≤ A := (Nat.mod_lt Y hAPos).le
  have hScaled : A ^ 2 * (t * q) ≤ 4 * Y + A ^ 2 * q := calc
    A ^ 2 * (t * q) = (A * q) * (A * t) := by ring
    _ = (A * q) * (R + c) := by rw [hT]
    _ = (A * q) * c + (A * q) * R := by ring
    _ ≤ (2 * r) * c + (A * q) * A :=
      Nat.add_le_add (Nat.mul_le_mul_right c hAq) (Nat.mul_le_mul_left (A * q) hR)
    _ = 2 * (r * c) + A ^ 2 * q := by ring
    _ ≤ 4 * Y + A ^ 2 * q := by
      simpa only [← Nat.mul_assoc] using
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcBound) (A ^ 2 * q)
  have hSquarePos : 0 < A ^ 2 := Nat.pow_pos hAPos
  have hProductBound : t * q ≤ 4 * Y / A ^ 2 + oddPartLimit2458 w := calc
    _ ≤ (4 * Y + A ^ 2 * q) / A ^ 2 :=
      (Nat.le_div_iff_mul_le hSquarePos).mpr (by rwa [Nat.mul_comm (t * q)])
    _ = 4 * Y / A ^ 2 + q := Nat.add_mul_div_left _ _ hSquarePos
    _ ≤ _ := Nat.add_le_add_left hqBound _
  refine ⟨t, htPos, hqPos, hqBound, hProductBound, ?_, ?_⟩
  · intro hyDvd
    have hElevenPrime : (11 : ℕ).Prime := by decide
    have hCoprime : Nat.Coprime (11 ^ 344) r :=
      (hElevenPrime.coprime_iff_not_dvd.mpr hr11).pow_left 344
    have hkDvd : 11 ^ 344 ∣ k := hCoprime.dvd_mul_right.mp (hkEq ▸ hyDvd)
    change 11 ^ 344 ∣ H + t
    rw [hIdentity]
    exact Nat.dvd_mul_left_of_dvd hkDvd (q * d)
  · intro hdDvd
    have hAtq : A * (t * q) = H + t + q * d + R * q := calc
      A * (t * q) = (A * t) * q := by ring
      _ = (R + c) * q := by rw [hT]
      _ = q * d * k + q * d + R * q := by dsimp only [c]; ring
      _ = H + t + q * d + R * q := by rw [hIdentity]
    have hAtqInt : (A : ℤ) * ((t : ℤ) * (q : ℤ)) =
        (H : ℤ) + (t : ℤ) + (q : ℤ) * (d : ℤ) + (R : ℤ) * (q : ℤ) := by
      exact_mod_cast hAtq
    have hACast : (A : ℤ) = 2 ^ w := by simp [A]
    have hLeft : (2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) +
        (1 - (R : ℤ)) * (q : ℤ) - (t : ℤ) =
        (H : ℤ) + (q : ℤ) * ((d : ℤ) + 1) := by
      rw [← hACast, hAtqInt]
      ring
    have hdDvdInt : (11 ^ 344 : ℤ) ∣ (d : ℤ) + 1 := by exact_mod_cast hdDvd
    have hdMod : (d : ℤ) + 1 ≡ 0 [ZMOD (11 ^ 344 : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr hdDvdInt
    change Int.ModEq (11 ^ 344)
      ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) + (1 - (R : ℤ)) * (q : ℤ) - (t : ℤ)) (H : ℤ)
    rw [hLeft]
    simpa only [mul_zero, add_zero] using (hdMod.mul_left (q : ℤ)).add_left (H : ℤ)

#print axioms terminal_cofactor_relations_at_2458

end OMA.Erdos1052Z11TerminalCofactorRelations2458
