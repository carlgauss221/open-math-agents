import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11FarShortCappedPowers

/-- Enumerate consecutive multiples by powers of a base up to the cap and fuel. -/
def cappedPowerMultiples (base cap : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, x =>
    if x ≤ cap then x :: cappedPowerMultiples base cap fuel (base * x) else []

/-- The cap preserves every admitted power when the base is positive. -/
theorem scaled_pow_mem_cappedPowerMultiples {base cap fuel M k : ℕ}
    (hBase : 1 ≤ base) (hk : k < fuel) (hCap : base ^ k * M ≤ cap) :
    base ^ k * M ∈ cappedPowerMultiples base cap fuel M := by
  induction fuel generalizing M k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ fuel ih =>
    have hM : M ≤ cap :=
      Nat.le_trans (Nat.le_mul_of_pos_left M (Nat.pow_pos hBase)) hCap
    rw [cappedPowerMultiples, if_pos hM]
    cases k with
    | zero => simp
    | succ k =>
      have hCap' : base ^ k * (base * M) ≤ cap := by
        simpa only [Nat.pow_succ, Nat.mul_assoc] using hCap
      have hRest := ih (Nat.lt_of_succ_lt_succ hk) hCap'
      exact List.mem_cons_of_mem M (by simpa only [Nat.pow_succ, Nat.mul_assoc] using hRest)

/-- Candidates for an earlier successor of shape `2^a * 11^j * M`. -/
def earlierValues (M : ℕ) : List ℕ :=
  (cappedPowerMultiples 11 ((5 * 10 ^ 33 + 1) / 2) 33 M).flatMap fun X =>
    (cappedPowerMultiples 2 (5 * 10 ^ 33 + 1) 112 (2 * X)).map (· - 1)

/-- Every earlier value of the stated shape within the three bounds is enumerated. -/
theorem far_short_earlier_value_mem {M a j z : ℕ}
    (ha : 1 ≤ a) (haUpper : a ≤ 112) (hj : j ≤ 32)
    (hShape : z + 1 = 2 ^ a * 11 ^ j * M) (hz : z ≤ 5 * 10 ^ 33) :
    z ∈ earlierValues M := by
  let X := 11 ^ j * M
  have hEq : (2 : ℕ) ^ (a - 1) * (2 * X) = z + 1 := calc
    _ = 2 ^ (a - 1 + 1) * X := by rw [Nat.pow_succ, Nat.mul_assoc]
    _ = 2 ^ a * X := by rw [Nat.sub_add_cancel ha]
    _ = z + 1 := by simpa only [X, Nat.mul_assoc] using hShape.symm
  have hZ : z + 1 ≤ 5 * 10 ^ 33 + 1 := Nat.add_le_add_right hz 1
  have h2X : 2 * X ≤ 5 * 10 ^ 33 + 1 := calc
    _ ≤ (2 : ℕ) ^ (a - 1) * (2 * X) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    _ = z + 1 := hEq
    _ ≤ _ := hZ
  have hX : X ≤ (5 * 10 ^ 33 + 1) / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr
      (by simpa only [Nat.mul_comm X 2] using h2X)
  have hOuter : X ∈ cappedPowerMultiples 11 ((5 * 10 ^ 33 + 1) / 2) 33 M :=
    scaled_pow_mem_cappedPowerMultiples (by decide) (Nat.lt_succ_of_le hj) hX
  have hInner : z + 1 ∈ cappedPowerMultiples 2 (5 * 10 ^ 33 + 1) 112 (2 * X) := by
    rw [← hEq]
    exact scaled_pow_mem_cappedPowerMultiples (by decide) (by omega) (hEq.symm ▸ hZ)
  exact List.mem_flatMap.mpr ⟨X, hOuter, List.mem_map.mpr ⟨z + 1, hInner, by simp⟩⟩

#print axioms scaled_pow_mem_cappedPowerMultiples
#print axioms far_short_earlier_value_mem

end OMA.Erdos1052Z11FarShortCappedPowers
