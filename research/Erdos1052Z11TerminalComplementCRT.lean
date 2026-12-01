import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11TerminalComplementCRT

/-- A seed divisor larger than its supplied prime has a complementary
factor in the joint residue class modulo the supplied prime and the seed modulus. -/
theorem no_supplier_of_complement_interval {r Y y d modulus least : ℕ}
    (hrPrime : r.Prime) (hModulus : 0 < modulus) (hModulusLt : modulus < r)
    (hOrder : r < y) (hLink : r ∣ y + 1) (hProduct : Y = y * d)
    (hdMod : d % modulus = 1) (hLeastMod : least % modulus = 1)
    (hLeastResidue : r ∣ Y + least) (hLeastLt : least < r * modulus)
    (hNoFit : Y < (2 * r - 1) * least) : False := by
  obtain ⟨k, hk⟩ := hLink
  have hkTwo : 2 ≤ k := by
    by_contra! hSmall
    have hMul : r * k ≤ r := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left r (show k ≤ 1 by omega)
    omega
  have hyLo : 2 * r - 1 ≤ y := by
    have hMul := Nat.mul_le_mul_left r hkTwo
    rw [Nat.mul_comm r 2, ← hk] at hMul
    omega
  have hdResidue : r ∣ Y + d := by
    have hMul := (show r ∣ y + 1 from ⟨k, hk⟩).mul_right d
    simpa only [hProduct, Nat.add_mul, Nat.one_mul] using hMul
  have hResidue : Y + d ≡ Y + least [MOD r] :=
    (Nat.modEq_zero_iff_dvd.mpr hdResidue).trans (Nat.modEq_zero_iff_dvd.mpr hLeastResidue).symm
  have hModR : d ≡ least [MOD r] := hResidue.add_left_cancel'
  have hModM : d ≡ least [MOD modulus] := hdMod.trans hLeastMod.symm
  have hCop : Nat.Coprime r modulus := hrPrime.coprime_iff_not_dvd.mpr fun hDiv =>
    hModulusLt.not_ge (Nat.le_of_dvd hModulus hDiv)
  have hBoth : d ≡ least [MOD r * modulus] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hCop).mp ⟨hModR, hModM⟩
  have hLeast : least ≤ d := by
    change d % (r * modulus) = least % (r * modulus) at hBoth
    rw [Nat.mod_eq_of_lt hLeastLt] at hBoth
    rw [← hBoth]
    exact Nat.mod_le _ _
  have hFit : (2 * r - 1) * least ≤ Y := hProduct.symm ▸ Nat.mul_le_mul hyLo hLeast
  exact hNoFit.not_ge hFit

#print axioms no_supplier_of_complement_interval

end OMA.Erdos1052Z11TerminalComplementCRT
