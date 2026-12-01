import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11FarTightElevenDirectResidue

/-- A positive correction that makes a number divisible by `M` is at
least the distance to the next strictly larger multiple. -/
theorem least_pos_correction_le_of_dvd_add {X M δ : ℕ}
    (hM : 0 < M) (hδ : 0 < δ) (hDvd : M ∣ X + δ) : M - X % M ≤ δ := by
  by_contra! hSmall
  have hRem := Nat.mod_lt X hM
  have hδM : δ < M := by omega
  have hSum : X % M + δ < M := by omega
  have hZero := Nat.dvd_iff_mod_eq_zero.mp hDvd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hδM, Nat.mod_eq_of_lt hSum] at hZero
  omega

/-- The direct supplier relation gives a small, positive correction
to the eleven seed modulo a prescribed binary power. -/
theorem eleven_direct_supplier_small_correction {s X y r : ℕ}
    (hs : 1321 ≤ s) (hX : 0 < X) (hCut : X < 2 ^ (s - 655))
    (hy : y ∣ X) (hrLe : r + 1 ≤ y) (hrDvd : r ∣ y + 1)
    (hrWeight : 2 ^ (s - 1320) ∣ r + 1) :
    ∃ δ : ℕ, 0 < δ ∧ δ < 2 ^ 667 ∧ 2 ^ (s - 1320) ∣ X + δ := by
  obtain ⟨a, ha⟩ := hy
  obtain ⟨k, hk⟩ := hrDvd
  have haPos : 0 < a := by
    by_contra! hZero
    rw [show a = 0 by omega, Nat.mul_zero] at ha
    omega
  let δ := a + a * k
  have hδPos : 0 < δ := by dsimp only [δ]; omega
  have hAkr : a * k * r = X + a := calc
    _ = a * (r * k) := by ac_rfl
    _ = a * (y + 1) := by rw [← hk]
    _ = X + a := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm a y, ← ha]
  have hDivEq : X + δ = (a * k) * (r + 1) := by
    dsimp only [δ]
    rw [Nat.mul_add, Nat.mul_one, hAkr, Nat.add_assoc]
  have hδr : δ * r = X + a * (r + 1) := by
    dsimp only [δ]
    rw [Nat.add_mul, hAkr, Nat.mul_add, Nat.mul_one]
    ac_rfl
  have hδrBound : δ * r ≤ 2 * X := calc
    _ = X + a * (r + 1) := hδr
    _ ≤ X + a * y := Nat.add_le_add_left (Nat.mul_le_mul_left _ hrLe) _
    _ = 2 * X := by rw [Nat.mul_comm a y, ← ha]; omega
  let d := s - 1321
  have hExp : s - 1320 = d + 1 := by dsimp only [d]; omega
  have hSize : 2 ^ d * 2 ≤ r + 1 := by
    simpa only [hExp, pow_succ] using Nat.le_of_dvd (Nat.succ_pos r) hrWeight
  have hHalf : (2 : ℕ) ^ d ≤ r := by
    have hPos : 0 < (2 : ℕ) ^ d := Nat.pow_pos Nat.zero_lt_two
    omega
  have hScale : 2 * 2 ^ (s - 655) = (2 : ℕ) ^ d * 2 ^ 667 := calc
    _ = 2 ^ 1 * 2 ^ (s - 655) := rfl
    _ = 2 ^ (1 + (s - 655)) := (Nat.pow_add _ _ _).symm
    _ = _ := by rw [← Nat.pow_add, show 1 + (s - 655) = d + 667 by dsimp only [d]; omega]
  have hδBound : (2 : ℕ) ^ d * δ < (2 : ℕ) ^ d * 2 ^ 667 := calc
    _ = δ * 2 ^ d := Nat.mul_comm _ _
    _ ≤ δ * r := Nat.mul_le_mul_left _ hHalf
    _ ≤ 2 * X := hδrBound
    _ < 2 * 2 ^ (s - 655) := Nat.mul_lt_mul_of_pos_left hCut Nat.zero_lt_two
    _ = _ := hScale
  refine ⟨δ, hδPos, Nat.lt_of_mul_lt_mul_left hδBound, ?_⟩
  rw [hDivEq]
  exact Nat.dvd_mul_left_of_dvd hrWeight _

/-- A binary lower scale for the seed gives a common modulus for all
binary indices in the strict upper window. -/
theorem residue_exponent_le_of_upper_power {s X logFloor : ℕ}
    (hFloor : 2 ^ logFloor ≤ X) (hCut : X < 2 ^ (s - 655)) :
    logFloor + 1 - 665 ≤ s - 1320 := by
  have hExp : logFloor < s - 655 := by
    by_contra! hGe
    exact hCut.not_ge ((Nat.pow_le_pow_right Nat.zero_lt_two hGe).trans hFloor)
  omega

/-- A residue gap at any smaller power of two excludes the direct supplier. -/
theorem far_tight_eleven_direct_supplier_impossible {s k X y r : ℕ}
    (hs : 1321 ≤ s) (hX : 0 < X) (hCut : X < 2 ^ (s - 655))
    (hy : y ∣ X) (hrLe : r + 1 ≤ y) (hrDvd : r ∣ y + 1)
    (hrWeight : 2 ^ (s - 1320) ∣ r + 1)
    (hk : k ≤ s - 1320) (hGap : 2 ^ 667 ≤ 2 ^ k - X % 2 ^ k) : False := by
  obtain ⟨δ, hδ, hδHi, hδDvd⟩ :=
    eleven_direct_supplier_small_correction hs hX hCut hy hrLe hrDvd hrWeight
  have hSmallDvd := (pow_dvd_pow (2 : ℕ) hk).trans hδDvd
  exact hδHi.not_ge (hGap.trans (least_pos_correction_le_of_dvd_add
    (Nat.pow_pos Nat.zero_lt_two) hδ hSmallDvd))

#print axioms least_pos_correction_le_of_dvd_add
#print axioms eleven_direct_supplier_small_correction
#print axioms residue_exponent_le_of_upper_power
#print axioms far_tight_eleven_direct_supplier_impossible

end OMA.Erdos1052Z11FarTightElevenDirectResidue
