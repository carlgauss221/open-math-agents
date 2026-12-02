import Erdos1052Z11DivideTerminalCongruencesEarly
import Erdos1052Z11ElevenTerminalOddPart

namespace OMA.Erdos1052Z11ExactTerminalCofactorProduct

open OMA.Erdos1052Z11DividedLatticeDataEarly
  (earlyElevenSeed earlyTerminalSeedQuotient earlyTerminalSeedRemainder
    earlyTerminalOddPartCap earlyTerminalCorrectionProductCap earlyTerminalDividedQuotient)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)

/-- The terminal link gives the exact corrected quotient as a product.
Both factors from the two large seed successors are retained. -/
theorem exact_terminal_cofactor_product {e w r y d q : ℕ}
    (hr : 2 ≤ r) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : earlyElevenSeed e = y * d) (hSuccessor : r + 1 = 2 ^ w * q)
    (hResidue : 0 < earlyTerminalSeedRemainder e w) :
    ∃ t k : ℕ, 0 < t ∧ 0 < q ∧ q ≤ earlyTerminalOddPartCap e w ∧
      t * q ≤ earlyTerminalCorrectionProductCap e w ∧ y + 1 = k * r ∧ 2 ≤ k ∧
      earlyTerminalSeedQuotient e w + t = q * d * k := by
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
  exact ⟨t, k, htPos, hqPos, hqBound, hProductBound, hkEq, hk, hIdentity⟩

/-- Dividing out a known eleven power from the terminal odd part
preserves both seed factors of the exact corrected quotient. -/
theorem divided_terminal_cofactor_product {e w lo q t d k : ℕ}
    (hq : 0 < q) (hPower : 11 ^ lo ∣ q)
    (hProduct : earlyTerminalSeedQuotient e w + t = q * d * k)
    (hV : t * q ≤ earlyTerminalCorrectionProductCap e w)
    (hQ : q ≤ earlyTerminalOddPartCap e w) :
    ∃ u v : ℕ, 0 < u ∧
      v ≤ earlyTerminalCorrectionProductCap e w / (11 ^ lo) ^ 2 ∧
      earlyTerminalDividedQuotient e w lo + v = u * d * k := by
  have hDvd : q ∣ earlyTerminalSeedQuotient e w + t := ⟨d * k, by rw [hProduct, Nat.mul_assoc]⟩
  obtain ⟨u, v, hqEq, htEq, hu, _, _, hvu, _, _, _⟩ :=
    OMA.Erdos1052Z11DivideTerminalCongruencesEarly.divide_terminal_congruences_early
      hq hPower hDvd hV hQ
  have hD : 0 < (11 : ℕ) ^ lo := Nat.pow_pos (by decide)
  have hv : v ≤ earlyTerminalCorrectionProductCap e w / (11 ^ lo) ^ 2 := by
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left v (Nat.succ_le_of_lt hu)).trans hvu
  refine ⟨u, v, hu, hv, ?_⟩
  calc
    _ = (earlyTerminalSeedQuotient e w + t) / 11 ^ lo := by
      symm
      rw [htEq, ← Nat.add_assoc]
      exact Nat.add_mul_div_left _ _ hD
    _ = (11 ^ lo * (u * d * k)) / 11 ^ lo := by rw [hProduct, hqEq]; congr 1; ac_rfl
    _ = _ := Nat.mul_div_cancel_left _ hD

#print axioms divided_terminal_cofactor_product

#print axioms exact_terminal_cofactor_product

end OMA.Erdos1052Z11ExactTerminalCofactorProduct
