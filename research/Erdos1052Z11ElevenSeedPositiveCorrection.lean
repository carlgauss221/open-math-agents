import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11ElevenSeedPositiveCorrection

/-- Combining a normalized eleven factor with its successor gives a positive
correction to the eleven power, divisible by the chosen binary power. -/
theorem eleven_seed_positive_correction {e y r U A j M D w : ℕ}
    (hy : 2 ≤ y) (hU : 0 < U) (hUM : U ≤ M) (hUD : U * A ≤ D)
    (hSeed : 122 * (U * y) = 1 + 11 ^ e)
    (hSucc : y + 1 = 2 * 11 ^ j * r * A) (hWeight : 2 ^ w ∣ r + 1) :
    ∃ c : ℕ, 0 < c ∧ c ≤ 1 + 122 * M + 244 * (1 + 122 * M) * D ∧
      2 ^ w ∣ 11 ^ e + c := by
  let Z := 244 * (11 ^ j * (U * A))
  let c := 1 + 122 * U + Z
  have hEq : 11 ^ e + (1 + 122 * U) = r * Z := calc
    _ = 122 * (U * (y + 1)) := by rw [Nat.mul_succ, Nat.mul_add, hSeed]; omega
    _ = _ := by rw [hSucc]; dsimp only [Z]; ring
  have hPowerDiv : (11 : ℕ) ^ j ∣ 11 ^ e + (1 + 122 * U) := by
    rw [hEq]
    exact ((dvd_mul_right _ _).trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)
  have hUnder : 1 + 122 * U < 11 ^ e := by
    have hBound : 122 * U * 2 ≤ 1 + 11 ^ e := by
      rw [← hSeed, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hy
    omega
  have hj : j ≤ e := by
    by_contra! hJE
    have hDiv := (pow_dvd_pow 11 hJE.le).trans hPowerDiv
    have hDivSmall := (Nat.dvd_add_iff_right (dvd_refl ((11 : ℕ) ^ e))).mpr hDiv
    exact hUnder.not_ge (Nat.le_of_dvd (by omega) hDivSmall)
  have hDivSmall := (Nat.dvd_add_iff_right (pow_dvd_pow 11 hj)).mpr hPowerDiv
  have hSmall : (11 : ℕ) ^ j ≤ 1 + 122 * U := Nat.le_of_dvd (by omega) hDivSmall
  have hClose : 11 ^ e + c = (r + 1) * Z := calc
    _ = (11 ^ e + (1 + 122 * U)) + Z := by simp only [c, Nat.add_assoc]
    _ = _ := by rw [hEq, Nat.add_mul, Nat.one_mul]
  have hM : 1 + 122 * U ≤ 1 + 122 * M := Nat.add_le_add_left (Nat.mul_le_mul_left _ hUM) _
  refine ⟨c, by dsimp [c]; omega, ?_, hClose.symm ▸ hWeight.trans (dvd_mul_right _ _)⟩
  calc
    c ≤ (1 + 122 * M) + 244 * ((1 + 122 * M) * D) :=
      Nat.add_le_add hM (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hSmall.trans hM) hUD))
    _ = _ := by ac_rfl

/-- Use power-of-ten bounds for the small seed and the joint cofactor product. -/
theorem eleven_seed_positive_correction_at_power_scale {e y r U A j k l w : ℕ}
    (hy : 2 ≤ y) (hU : 0 < U) (hUM : U ≤ 10 ^ k) (hUD : U * A ≤ 10 ^ l)
    (hSeed : 122 * (U * y) = 1 + 11 ^ e)
    (hSucc : y + 1 = 2 * 11 ^ j * r * A) (hWeight : 2 ^ w ∣ r + 1) :
    ∃ c : ℕ, 0 < c ∧ c ≤ 10 ^ (l + 5 + k) ∧ 2 ^ w ∣ 11 ^ e + c := by
  let M : ℕ := 10 ^ k
  let D : ℕ := 10 ^ l
  obtain ⟨c, hc, hCap, hDvd⟩ := eleven_seed_positive_correction hy hU hUM hUD hSeed hSucc hWeight
  have hM : 1 ≤ M := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hD : 1 ≤ D := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hBound : 1 + 122 * M + 244 * (1 + 122 * M) * D ≤ 10 ^ (l + 5 + k) := calc
    _ = (1 + 122 * M) * (1 + 244 * D) := by ring
    _ ≤ (123 * M) * (245 * D) := Nat.mul_le_mul (by omega) (by omega)
    _ = (123 * 245) * (D * M) := by ac_rfl
    _ ≤ (10 : ℕ) ^ 5 * (D * M) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by dsimp only [D, M]; rw [← Nat.mul_assoc, ← pow_add, ← pow_add, Nat.add_comm 5 l]
  exact ⟨c, hc, hCap.trans hBound, hDvd⟩

/-- Use the individual small-prime cutoff to bound the small seed product. -/
theorem eleven_seed_positive_correction_at_scale {e y r U A j k l w : ℕ}
    (hy : 2 ≤ y) (hU : 0 < U) (hUM : U ≤ 10 ^ (45 * k)) (hUD : U * A ≤ 10 ^ l)
    (hSeed : 122 * (U * y) = 1 + 11 ^ e)
    (hSucc : y + 1 = 2 * 11 ^ j * r * A) (hWeight : 2 ^ w ∣ r + 1) :
    ∃ c : ℕ, 0 < c ∧ c ≤ 10 ^ (l + 5 + 45 * k) ∧ 2 ^ w ∣ 11 ^ e + c :=
  eleven_seed_positive_correction_at_power_scale (k := 45 * k)
    hy hU hUM hUD hSeed hSucc hWeight

/-- A bounded positive correction cannot make an integer a multiple of a
modulus when its residue and the bound fit below that modulus. -/
theorem positive_correction_not_dvd {a c M D : ℕ} (hc : 0 < c)
    (hCD : c ≤ D) (hClear : a % M + D < M) : ¬ M ∣ a + c := by
  intro hDvd
  have hEq : a % M + c ≡ 0 [MOD M] :=
    ((Nat.mod_modEq a M).add_right c).trans (Nat.modEq_zero_iff_dvd.mpr hDvd)
  have hBound : a % M + c < M := (Nat.add_le_add_left hCD _).trans_lt hClear
  have hZero := Nat.dvd_iff_mod_eq_zero.mp (Nat.modEq_zero_iff_dvd.mp hEq)
  rw [Nat.mod_eq_of_lt hBound] at hZero
  exact (Nat.add_pos_right _ hc).ne' hZero

#print axioms eleven_seed_positive_correction
#print axioms eleven_seed_positive_correction_at_power_scale
#print axioms eleven_seed_positive_correction_at_scale
#print axioms positive_correction_not_dvd

end OMA.Erdos1052Z11ElevenSeedPositiveCorrection
