import Erdos1052Z11FarShortCappedPowers
import Erdos1052Z11FarUpperMiddleElevenShapeCheck
import Erdos1052Z11FarShortElevenPrimeSeedShapes

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarShortCappedPowers (earlierValues far_short_earlier_value_mem)

open OMA.Erdos1052Z11FarShortElevenSeedShapes (farShortSingleFreeMultipliers FarShortPrimeLaterMultiplier)
open OMA.Erdos1052Z11FarUpperMiddleElevenShapeCheck
  (upperMiddleElevenMultiplierCheck upper_middle_eleven_shape_not_dvd_of_multiplier_check)
open OMA.Erdos1052Z11FarUpperMiddleElevenComposite (farUpperMiddleElevenHalfIndices)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

/-- The product of primes from 5 through 53 is smaller than the exterior floor. -/
private def predecessorGcd (z : ℕ) : ℕ := z.gcd 5431526412865007455

private theorem predecessor_gcd_eq_one {z : ℕ} (hFloor : 58922351164924629223 ≤ z)
    (hPrime : z.Prime) : predecessorGcd z = 1 := by
  apply hPrime.coprime_iff_not_dvd.mpr
  intro hDvd
  have hLe := Nat.le_of_dvd (by decide : (0 : ℕ) < 5431526412865007455) hDvd
  omega

private def nestedFreeCheck (b z : ℕ) : Bool :=
  if 58922351164924629223 ≤ z ∧ z % 3 = 1 ∧ predecessorGcd z = 1 then
    (farShortSingleFreeMultipliers b).all fun f =>
      if 2 * (z * f) ≤ 10 ^ 34 + 1 then upperMiddleElevenMultiplierCheck 13 (z * f) else true
  else true

def nestedBaseCheck (b M : ℕ) : Bool :=
  (earlierValues M).all (nestedFreeCheck b)

def nestedCoreCheck (b : ℕ) (bases : List ℕ) : Bool :=
  bases.all (nestedBaseCheck b)

def nestedCatalogCheck (b : ℕ) (catalog : List ℕ) : Bool :=
  catalog.all fun d => (farShortSingleFreeMultipliers b).all fun f => nestedBaseCheck b (d * f)

theorem nestedCoreCheck_append {b : ℕ} {xs ys : List ℕ}
    (hX : nestedCoreCheck b xs = true) (hY : nestedCoreCheck b ys = true) :
    nestedCoreCheck b (xs ++ ys) = true := by
  unfold nestedCoreCheck at *
  rw [List.all_append, hX, hY]
  rfl

theorem nestedCatalogCheck_append {b : ℕ} {xs ys : List ℕ}
    (hX : nestedCatalogCheck b xs = true) (hY : nestedCatalogCheck b ys = true) :
    nestedCatalogCheck b (xs ++ ys) = true := by
  unfold nestedCatalogCheck at *
  rw [List.all_append, hX, hY]
  rfl

/-- A predecessor shape with two verified families of starting multipliers
supplies no small prime divisor of the eleven seed. -/
theorem far_upper_middle_eleven_nested_shape_not_dvd_of_checks {b t q j M : ℕ}
    (hCore : nestedCoreCheck b (farSmallBinaryCoreMultiplierList b) = true)
    (hCatalog : nestedCatalogCheck b farNinePrimeList = true)
    (ht : t ∈ farUpperMiddleElevenHalfIndices) (hM : FarShortPrimeLaterMultiplier b j M)
    (hj : j ≤ 32) (hLo : 58922351164924629223 ≤ q) (hHi : q ≤ 10 ^ 34)
    (hOrder : 4 * t ∣ q - 1) (hShape : q + 1 = 2 * 11 ^ j * M) : ¬ q ∣ 1 + 11 ^ (2 * t) := by
  obtain ⟨z, f, hzLo, hzHi, ⟨a, k, base, ha, haHi, hk, hzShape, hBase⟩, hf, rfl, hjMax, hzPrime, hzThree⟩ := hM
  have hzMem := far_short_earlier_value_mem ha haHi hk hzShape hzHi
  have hBaseCheck : nestedBaseCheck b base = true := by
    rcases hBase with hCoreMem | ⟨d, hd, g, hg, rfl⟩
    · exact List.all_eq_true.mp hCore base hCoreMem
    · exact List.all_eq_true.mp (List.all_eq_true.mp hCatalog d hd) g hg
  have hzCheck := List.all_eq_true.mp hBaseCheck z hzMem
  unfold nestedFreeCheck at hzCheck
  rw [if_pos ⟨hzLo, hzThree, predecessor_gcd_eq_one hzLo hzPrime⟩] at hzCheck
  have hChecked := List.all_eq_true.mp hzCheck f hf
  have hCap : 2 * (z * f) ≤ 10 ^ 34 + 1 := calc
    _ = 2 * 1 * (z * f) := by rw [mul_one]
    _ ≤ 2 * 11 ^ j * (z * f) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide)))
    _ = q + 1 := hShape.symm
    _ ≤ _ := Nat.add_le_add_right hHi 1
  rw [if_pos hCap] at hChecked
  exact upper_middle_eleven_shape_not_dvd_of_multiplier_check hChecked ht hj hjMax hLo hHi hOrder hShape

#print axioms far_upper_middle_eleven_nested_shape_not_dvd_of_checks

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
