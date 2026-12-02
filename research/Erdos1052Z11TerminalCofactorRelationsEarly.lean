import Erdos1052Z11DividedLatticeDataEarly
import Erdos1052Z11ElevenTerminalOddPart

namespace OMA.Erdos1052Z11TerminalCofactorRelationsEarly

open OMA.Erdos1052Z11DividedLatticeDataEarly
  (earlyElevenSeed earlyTerminalSeedQuotient earlyTerminalSeedRemainder
    earlyTerminalOddPartCap earlyTerminalCorrectionProductCap)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)

/-- The terminal link bounds the correction product and gives congruences for either large
supplier. The same correction quotient works for every power of eleven. -/
theorem terminal_cofactor_relations_early {e w r y d q z s : ℕ}
    (hr : 2 ≤ r) (hr11 : ¬ 11 ∣ r) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : earlyElevenSeed e = y * d) (hSuccessor : r + 1 = 2 ^ w * q)
    (hResidue : 0 < earlyTerminalSeedRemainder e w) (hd : d = z * s) :
    ∃ t : ℕ, 0 < t ∧ 0 < q ∧ q ≤ earlyTerminalOddPartCap e w ∧
      t * q ≤ earlyTerminalCorrectionProductCap e w ∧ q ∣ earlyTerminalSeedQuotient e w + t ∧
      (∀ {a : ℕ}, 11 ^ a ∣ y + 1 → 11 ^ a ∣ earlyTerminalSeedQuotient e w + t) ∧
      (∀ {a : ℕ}, 11 ^ a ∣ z + 1 → Int.ModEq (11 ^ a)
        ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) -
          (earlyTerminalSeedRemainder e w : ℤ) * (q : ℤ) + (s : ℤ) * (q : ℤ) - (t : ℤ))
        (earlyTerminalSeedQuotient e w : ℤ)) := by
  let A : ℕ := 2 ^ w
  let Y := earlyElevenSeed e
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
  have hqBound : q ≤ earlyTerminalOddPartCap e w :=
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
  have hProductBound : t * q ≤ earlyTerminalCorrectionProductCap e w := calc
    _ ≤ (4 * Y + A ^ 2 * q) / A ^ 2 :=
      (Nat.le_div_iff_mul_le hSquarePos).mpr (by rwa [Nat.mul_comm (t * q)])
    _ = 4 * Y / A ^ 2 + q := Nat.add_mul_div_left _ _ hSquarePos
    _ ≤ _ := Nat.add_le_add_left hqBound _
  have hqDvd : q ∣ H + t := ⟨d * k, by simpa only [Nat.mul_assoc] using hIdentity⟩
  refine ⟨t, htPos, hqPos, hqBound, hProductBound, hqDvd, ?_, ?_⟩
  · intro a hyDvd
    have hElevenPrime : (11 : ℕ).Prime := by decide
    have hCoprime : Nat.Coprime (11 ^ a) r :=
      (hElevenPrime.coprime_iff_not_dvd.mpr hr11).pow_left a
    have hkDvd : 11 ^ a ∣ k := hCoprime.dvd_mul_right.mp (hkEq ▸ hyDvd)
    change 11 ^ a ∣ H + t
    rw [hIdentity]
    exact Nat.dvd_mul_left_of_dvd hkDvd (q * d)
  · intro a hzDvd
    have hAtq : A * (t * q) = H + t + q * d + R * q := calc
      A * (t * q) = (A * t) * q := by ring
      _ = (R + c) * q := by rw [hT]
      _ = q * d * k + q * d + R * q := by dsimp only [c]; ring
      _ = H + t + q * d + R * q := by rw [hIdentity]
    have hAtqInt : (A : ℤ) * ((t : ℤ) * (q : ℤ)) =
        (H : ℤ) + (t : ℤ) + (q : ℤ) * (d : ℤ) + (R : ℤ) * (q : ℤ) := by
      exact_mod_cast hAtq
    have hACast : (A : ℤ) = 2 ^ w := by simp [A]
    have hdInt : (d : ℤ) = (z : ℤ) * (s : ℤ) := by exact_mod_cast hd
    have hLeft : (2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) -
        (R : ℤ) * (q : ℤ) + (s : ℤ) * (q : ℤ) - (t : ℤ) =
        (H : ℤ) + ((q : ℤ) * (s : ℤ)) * ((z : ℤ) + 1) := by
      rw [← hACast, hAtqInt, hdInt]
      ring
    have hzDvdInt : (11 ^ a : ℤ) ∣ (z : ℤ) + 1 := by exact_mod_cast hzDvd
    have hzMod : (z : ℤ) + 1 ≡ 0 [ZMOD (11 ^ a : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr hzDvdInt
    change Int.ModEq (11 ^ a)
      ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) - (R : ℤ) * (q : ℤ) +
        (s : ℤ) * (q : ℤ) - (t : ℤ)) (H : ℤ)
    rw [hLeft]
    simpa only [mul_zero, add_zero] using
      (hzMod.mul_left ((q : ℤ) * (s : ℤ))).add_left (H : ℤ)

#print axioms terminal_cofactor_relations_early

end OMA.Erdos1052Z11TerminalCofactorRelationsEarly
