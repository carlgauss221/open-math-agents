import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace OMA.Erdos1052Z11ElevenSupplierResidueBound

/-- A lower bound on `(r + 1) * C` bounds the least positive correction
to the seed quotient modulo twice a divisor of `r + 1`. -/
theorem eleven_supplier_joint_residue_bound {B C D r c d l : ℕ}
    (hd : 0 < d) (hr : r + 1 ≤ c) (hSource : c + 1 = r * l)
    (hB : B ∣ r + 1) (hrOdd : Odd r) (hcOdd : Odd c)
    (hSize : D ≤ (r + 1) * C) :
    (2 * B - (c * d) % (2 * B)) * (2 * D - 3 * C) ≤ 3 * (c * d) * C := by
  let M := 2 * B
  have hrPos : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hSource
  have hl : 2 ≤ l := by
    by_contra! hl'
    have hMul : r * l ≤ r := by
      simpa only [mul_one] using Nat.mul_le_mul_left r (show l ≤ 1 by omega)
    omega
  have hBound : (l + 1) * (2 * r - 1) ≤ 3 * c := by
    have hLower : 1 ≤ 2 * r := by omega
    have hMul := Nat.mul_le_mul_right (r + 1) hl
    zify [hLower] at hSource hMul ⊢
    nlinarith only [hSource, hMul]
  have hScale : 2 * D - 3 * C ≤ (2 * r - 1) * C := calc
    _ ≤ 2 * ((r + 1) * C) - 3 * C :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hSize) _
    _ = _ := by
      rw [← Nat.mul_assoc, ← Nat.sub_mul, show 2 * (r + 1) - 3 = 2 * r - 1 by omega]
  have hrNotEven := Nat.not_even_iff.mpr (Nat.odd_iff.mp hrOdd)
  have hcEven : Even (c + 1) := Nat.even_add_one.mpr (Nat.not_even_iff.mpr (Nat.odd_iff.mp hcOdd))
  have hProductEven : Even (r * l) := hSource ▸ hcEven
  have hlEven : Even l := (Nat.even_mul.mp hProductEven).resolve_left hrNotEven
  have hTwo : 2 ∣ l * d := dvd_mul_of_dvd_left (even_iff_two_dvd.mp hlEven) d
  have hSum : c * d + d * (l + 1) = (r + 1) * (l * d) := calc
    _ = (c + 1) * d + l * d := by ring
    _ = _ := by rw [hSource]; ring
  have hEq : M ∣ c * d + d * (l + 1) := by
    rw [hSum, show M = B * 2 from Nat.mul_comm _ _]
    exact Nat.mul_dvd_mul hB hTwo
  have hMod : M ∣ (c * d) % M + d * (l + 1) := by
    apply (Nat.dvd_add_left (dvd_mul_right M (c * d / M))).mp
    rw [add_right_comm, Nat.mod_add_div]
    exact hEq
  have hPos : 0 < (c * d) % M + d * (l + 1) :=
    (Nat.mul_pos hd (Nat.succ_pos l)).trans_le (Nat.le_add_left _ _)
  have hDiff : M - (c * d) % M ≤ d * (l + 1) := by
    have := Nat.le_of_dvd hPos hMod
    omega
  calc
    _ ≤ d * (l + 1) * (2 * D - 3 * C) := Nat.mul_le_mul_right _ hDiff
    _ ≤ d * (l + 1) * ((2 * r - 1) * C) := Nat.mul_le_mul_left _ hScale
    _ = d * ((l + 1) * (2 * r - 1)) * C := by ac_rfl
    _ ≤ (d * (3 * c)) * C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBound)
    _ = _ := by ac_rfl

/-- If a seed prime c supplies r and c*d is the seed quotient, the
least positive correction modulo twice a divisor of r+1 is bounded by
the size of c, provided c and r are odd. -/
theorem eleven_supplier_scaled_residue_bound {B r c d l : ℕ}
    (hd : 0 < d) (hr : r + 1 ≤ c) (hSource : c + 1 = r * l)
    (hB : B ∣ r + 1) (hrOdd : Odd r) (hcOdd : Odd c) :
    (2 * B - (c * d) % (2 * B)) * (2 * B - 3) ≤ 3 * (c * d) := by
  have hSize : B ≤ (r + 1) * 1 := by
    simpa only [Nat.mul_one] using Nat.le_of_dvd (Nat.succ_pos r) hB
  simpa only [Nat.mul_one] using
    eleven_supplier_joint_residue_bound hd hr hSource hB hrOdd hcOdd hSize

#print axioms eleven_supplier_joint_residue_bound
#print axioms eleven_supplier_scaled_residue_bound

end OMA.Erdos1052Z11ElevenSupplierResidueBound
