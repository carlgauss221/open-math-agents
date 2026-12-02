import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11SmallElevenCofactor3100

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 8000

/-- Only the small cofactor can provide the eleven weight of the large
eleven-seed prime's successor. -/
theorem eleven_power_le_cofactor {e x y j : ℕ}
    (hScale : 122 * (x * y) = 1 + 11 ^ e) (hSmall : 122 * x + 1 < 11 ^ e)
    (hDvd : 11 ^ j ∣ y + 1) : 11 ^ j ≤ 122 * x + 1 := by
  have hRem : ∀ {i : ℕ}, i ≤ j → i ≤ e → 11 ^ i ∣ 122 * x + 1 := by
    intro i hij hie
    have hY := (Nat.pow_dvd_pow 11 hij).trans hDvd
    have hE := Nat.pow_dvd_pow 11 hie
    apply (Nat.dvd_add_iff_right hE).mpr
    have hEq : 11 ^ e + (122 * x + 1) = (122 * x) * (y + 1) := by
      rw [mul_add, mul_one, mul_assoc, hScale]
      ac_rfl
    rw [hEq]
    exact hY.mul_left (122 * x)
  have hj : j < e := by
    by_contra! h
    exact hSmall.not_ge (Nat.le_of_dvd (Nat.succ_pos _) (hRem h le_rfl))
  exact Nat.le_of_dvd (Nat.succ_pos _) (hRem le_rfl hj.le)

private theorem small_eleven_constants {e : ℕ}
    (he : e ∈ ({1574, 1646, 1658, 1906, 1954, 2362, 2446, 2458, 2558} : Finset ℕ)) :
    122 ∣ 1 + 11 ^ e ∧
      122 * 10 ^ 45 + 1 < 11 ^ e ∧
      ((1 + 11 ^ e) / 122) % 2 ^ 3100 +
        10 ^ 45 * (2 * (122 * 10 ^ 45 + 1) * 10 ^ 646 + 1) < 2 ^ 3100 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- A controlled product of ordinary successor factors bounds the quotient
after removing the unique large divisor. -/
theorem eleven_successor_cofactor_le {e x y r j d k : ℕ}
    (he : e ∈ ({1574, 1646, 1658, 1906, 1954, 2362, 2446, 2458, 2558} : Finset ℕ))
    (hxHi : x ≤ 10 ^ 45) (hY : x * y = (1 + 11 ^ e) / 122)
    (hrPos : 0 < r) (hSucc : y + 1 = r * k)
    (hShape : y + 1 = 2 * 11 ^ j * r * d) (hd : d ≤ 10 ^ 646) :
    k ≤ 2 * (122 * x + 1) * 10 ^ 646 := by
  obtain ⟨hDiv, hxSmall, _⟩ := small_eleven_constants he
  have hScale : 122 * (x * y) = 1 + 11 ^ e := by
    rw [hY]
    exact Nat.mul_div_cancel' hDiv
  have hSmall : 122 * x + 1 < 11 ^ e :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 122 hxHi) 1).trans_lt hxSmall
  have hEleven : 11 ^ j ∣ y + 1 := by
    rw [hShape]
    exact ((dvd_mul_left (11 ^ j) 2).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hWeight := eleven_power_le_cofactor hScale hSmall hEleven
  apply Nat.le_of_mul_le_mul_left _ hrPos
  calc
    r * k = y + 1 := hSucc.symm
    _ = r * (2 * 11 ^ j * d) := by rw [hShape]; ac_rfl
    _ ≤ r * (2 * (122 * x + 1) * 10 ^ 646) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hWeight) hd)

/-- The residue of the normalized seed modulo \(2^{3100}\) leaves more
room than the strictly positive correction from the small prime factor. -/
theorem small_eleven_cofactor_impossible {e x y r k : ℕ}
    (he : e ∈ ({1574, 1646, 1658, 1906, 1954, 2362, 2446, 2458, 2558} : Finset ℕ))
    (hxPos : 0 < x) (hxHi : x ≤ 10 ^ 45)
    (hY : x * y = (1 + 11 ^ e) / 122) (hSucc : y + 1 = r * k)
    (hPower : 2 ^ 3100 ∣ r + 1) (hK : k ≤ 2 * (122 * x + 1) * 10 ^ 646) : False := by
  let M : ℕ := 2 ^ 3100
  let D := x * (k + 1)
  have hDPos : 0 < D := Nat.mul_pos hxPos (Nat.succ_pos _)
  have hKMax : k ≤ 2 * (122 * 10 ^ 45 + 1) * 10 ^ 646 :=
    hK.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.mul_le_mul_left 122 hxHi) 1)))
  have hDMax : D ≤ 10 ^ 45 * (2 * (122 * 10 ^ 45 + 1) * 10 ^ 646 + 1) :=
    Nat.mul_le_mul hxHi (Nat.add_le_add_right hKMax 1)
  have hTiny : ((1 + 11 ^ e) / 122) % M + D < M :=
    (Nat.add_le_add_left hDMax _).trans_lt (small_eleven_constants he).2.2
  have hEq : ((1 + (11 : ℕ) ^ e) / 122) + D = (x * k) * (r + 1) := by
    rw [← hY]
    dsimp only [D]
    calc
      x * y + x * (k + 1) = x * ((y + 1) + k) := by ring
      _ = _ := by rw [hSucc]; ring
  have hZero : (((1 + (11 : ℕ) ^ e) / 122) + D) % M = 0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    rw [hEq]
    exact hPower.mul_left (x * k)
  have hDLt : D < M := (Nat.le_add_left D _).trans_lt hTiny
  have hRem : (((1 + (11 : ℕ) ^ e) / 122) + D) % M = ((1 + (11 : ℕ) ^ e) / 122) % M + D := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hDLt, Nat.mod_eq_of_lt hTiny]
  rw [hRem] at hZero
  exact (ne_of_gt (lt_of_lt_of_le hDPos (Nat.le_add_left _ _))) hZero

#print axioms eleven_power_le_cofactor
#print axioms eleven_successor_cofactor_le
#print axioms small_eleven_cofactor_impossible

end OMA.Erdos1052Z11SmallElevenCofactor3100
