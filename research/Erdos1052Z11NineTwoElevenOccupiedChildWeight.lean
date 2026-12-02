import Erdos1052Z11SophieCofactorWeightObstruction

namespace OMA.Erdos1052Z11NineTwoElevenOccupiedChildWeight

open OMA.Erdos1052Z11SophieCofactorWeightObstruction (sophie_cofactor_successor_impossible)

set_option Elab.async false

/-- A factor of an occupied Sophie block with a large cofactor cannot supply
an odd successor whose binary weight reaches `h - 14`. -/
theorem occupied_sophie_child_weight_le {h R d x s v : ℕ}
    (hh : 1328 ≤ h) (hd : (2 : ℕ) ^ 64 ≤ d) (hx : 3 ≤ x)
    (hxOdd : Odd x) (hsOdd : Odd s) (hSeed : d * x = R)
    (hShape : R = 2 * ((2 : ℕ) ^ h) ^ 2 + 2 * 2 ^ h + 1 ∨
      R + 2 * 2 ^ h = 2 * ((2 : ℕ) ^ h) ^ 2 + 1)
    (hLink : s ∣ x + 1) (hPow : (2 : ℕ) ^ v ∣ s + 1) : v ≤ h - 15 := by
  by_contra! hLarge
  let M : ℕ := 2 ^ (h - 14)
  have hM : 4 ≤ M := calc
    4 = (2 : ℕ) ^ 2 := by decide
    _ ≤ M := Nat.pow_le_pow_right (by decide) (show 2 ≤ h - 14 by omega)
  have hScale : 16384 * M = (2 : ℕ) ^ h := by
    dsimp only [M]
    rw [show (16384 : ℕ) = 2 ^ 14 by decide +kernel, ← pow_add,
      show 14 + (h - 14) = h by omega]
  have hShapeM : R = 2 * (16384 * M) ^ 2 + 2 * (16384 * M) + 1 ∨
      R + 2 * (16384 * M) = 2 * (16384 * M) ^ 2 + 1 := by
    rwa [hScale]
  have hMDvd : M ∣ s + 1 := (pow_dvd_pow 2 (show h - 14 ≤ v by omega)).trans hPow
  exact sophie_cofactor_successor_impossible hM hd hx hxOdd hsOdd hSeed hShapeM hLink hMDvd

#print axioms occupied_sophie_child_weight_le

end OMA.Erdos1052Z11NineTwoElevenOccupiedChildWeight
