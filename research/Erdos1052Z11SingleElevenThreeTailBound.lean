import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11SingleElevenThreeTailBound

/-- The equation with a single large eleven factor bounds the remaining
nonseed and the eleven seed power using the known rational denominator. -/
theorem eleven_three_tail_cross_product_bound {A D Q y r s : ℕ}
    (hA : 0 < A) (hQ : 0 < Q) (hs : 0 < s)
    (hBelow : r + 1 ≤ y) (hSeed : 1 + Q = 122 * (y * s))
    (hEq : 2 * D * r * Q = A * (r + 1) * (Q + (1 + 122 * s))) :
    A < 2 * D ∧ r ≤ 3 * A ∧ Q ≤ 1476 * D ^ 2 * s := by
  let c := 1 + 122 * s
  have hc : 0 < c := by dsimp only [c]; omega
  have hRightPos : 0 < A * (r + 1) := Nat.mul_pos hA (Nat.succ_pos r)
  have hAHi : A < 2 * D := by
    have h := calc
      A * r * Q ≤ A * (r + 1) * Q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ r))
      _ < A * (r + 1) * (Q + c) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right hc) hRightPos
      _ = 2 * D * r * Q := hEq.symm
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h)
  let d := 2 * D - A
  have hd : A + d = 2 * D := Nat.add_sub_of_le hAHi.le
  have hdPos : 0 < d := Nat.sub_pos_of_lt hAHi
  have hSplit : d * r * Q = A * Q + A * (r + 1) * c := Nat.add_left_cancel (calc
    A * r * Q + d * r * Q = (A + d) * r * Q := by ring
    _ = 2 * D * r * Q := by rw [hd]
    _ = A * (r + 1) * (Q + c) := hEq
    _ = A * r * Q + (A * Q + A * (r + 1) * c) := by ring)
  have hCoeff : A < d * r := Nat.lt_of_mul_lt_mul_right (calc
    A * Q < A * Q + A * (r + 1) * c :=
      Nat.lt_add_of_pos_right (Nat.mul_pos hRightPos hc)
    _ = d * r * Q := hSplit.symm)
  have hReduced : (d * r - A) * Q = A * (r + 1) * c := Nat.add_left_cancel (calc
    A * Q + (d * r - A) * Q = (A + (d * r - A)) * Q := by rw [Nat.add_mul]
    _ = d * r * Q := by rw [Nat.add_sub_of_le hCoeff.le]
    _ = A * Q + A * (r + 1) * c := hSplit)
  have hSeedLower : (r + 1) * (122 * s) ≤ Q + 1 := calc
    _ ≤ y * (122 * s) := Nat.mul_le_mul_right _ hBelow
    _ = 122 * (y * s) := by ring
    _ = Q + 1 := hSeed.symm.trans (Nat.add_comm _ _)
  have hcTwo : c + 2 ≤ 2 * (122 * s) := by dsimp only [c]; omega
  have hSmall : (r + 1) * c ≤ 2 * Q := by
    have h := calc
      (r + 1) * c + 2 ≤ (r + 1) * c + (r + 1) * 2 := by omega
      _ = (r + 1) * (c + 2) := by exact (Nat.mul_add _ _ _).symm
      _ ≤ (r + 1) * (2 * (122 * s)) := Nat.mul_le_mul_left _ hcTwo
      _ = 2 * ((r + 1) * (122 * s)) := by ring
      _ ≤ 2 * (Q + 1) := Nat.mul_le_mul_left 2 hSeedLower
    omega
  have hDr : d * r ≤ 3 * A := Nat.le_of_mul_le_mul_right (calc
    d * r * Q = A * Q + A * (r + 1) * c := hSplit
    _ = A * Q + A * ((r + 1) * c) := by rw [Nat.mul_assoc]
    _ ≤ A * Q + A * (2 * Q) := Nat.add_le_add_left (Nat.mul_le_mul_left A hSmall) _
    _ = 3 * A * Q := by ring) hQ
  have hr : r ≤ 3 * A := (Nat.le_mul_of_pos_left r hdPos).trans hDr
  have hQBound : Q ≤ A * (r + 1) * c :=
    hReduced ▸ Nat.le_mul_of_pos_left Q (Nat.sub_pos_of_lt hCoeff)
  have hrHi : r + 1 ≤ 6 * D := by omega
  have hcHi : c ≤ 123 * s := by dsimp only [c]; omega
  refine ⟨hAHi, hr, hQBound.trans ?_⟩
  calc
    _ ≤ (2 * D) * (6 * D) * (123 * s) :=
      Nat.mul_le_mul (Nat.mul_le_mul hAHi.le hrHi) hcHi
    _ = 1476 * D ^ 2 * s := by ring

/-- Cancel the singleton eleven factor in the rational balance. -/
theorem eleven_three_tail_cross_product_of_balance {A D Q y r s : ℕ}
    (hD : 0 < D) (hQ : 0 < Q) (hy : 0 < y) (hr : 0 < r)
    (hSeed : 1 + Q = 122 * (y * s))
    (hBalance : ((A : ℚ) / (D : ℚ)) *
      ((((Q : ℚ) + 1) / (Q : ℚ)) * (((y : ℚ) + 1) / (y : ℚ)) *
        (((r : ℚ) + 1) / (r : ℚ))) = 2) :
    2 * D * r * Q = A * (r + 1) * (Q + (1 + 122 * s)) := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hq : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hyy : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hrr : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hSeedRat : (Q : ℚ) + 1 = 122 * ((y : ℚ) * (s : ℚ)) := by
    exact_mod_cast (Nat.add_comm Q 1).trans hSeed
  have hProduct : ((Q : ℚ) + 1) * ((y : ℚ) + 1) =
      (y : ℚ) * ((Q : ℚ) + (1 + 122 * (s : ℚ))) := calc
    _ = ((Q : ℚ) + 1) * (y : ℚ) + ((Q : ℚ) + 1) := by ring
    _ = ((Q : ℚ) + 1) * (y : ℚ) + 122 * ((y : ℚ) * (s : ℚ)) :=
      congrArg (fun x : ℚ => ((Q : ℚ) + 1) * (y : ℚ) + x) hSeedRat
    _ = _ := by ring
  have hCancel : (((Q : ℚ) + 1) / (Q : ℚ)) * (((y : ℚ) + 1) / (y : ℚ)) =
      ((Q : ℚ) + (1 + 122 * (s : ℚ))) / (Q : ℚ) := calc
    _ = (((Q : ℚ) + 1) * ((y : ℚ) + 1)) / ((Q : ℚ) * (y : ℚ)) := by rw [div_mul_div_comm]
    _ = ((y : ℚ) * ((Q : ℚ) + (1 + 122 * (s : ℚ)))) / ((Q : ℚ) * (y : ℚ)) := by rw [hProduct]
    _ = _ := by field_simp [hq, hyy]
  rw [hCancel] at hBalance
  have hScaled := congrArg (fun x : ℚ => x * ((D : ℚ) * (r : ℚ) * (Q : ℚ))) hBalance
  have hCross : 2 * (D : ℚ) * (r : ℚ) * (Q : ℚ) =
      (A : ℚ) * ((r : ℚ) + 1) * ((Q : ℚ) + (1 + 122 * (s : ℚ))) := calc
    _ = 2 * ((D : ℚ) * (r : ℚ) * (Q : ℚ)) := by ring
    _ = _ := hScaled.symm.trans (by field_simp [hd, hrr, hq])
  exact_mod_cast hCross

/-- A single large eleven factor and its successor leave a quadratic bound
in the known rational denominator. -/
theorem eleven_three_tail_bound_of_balance {A D Q y r s : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hQ : 0 < Q) (hr : 0 < r) (hs : 0 < s)
    (hBelow : r + 1 ≤ y) (hSeed : 1 + Q = 122 * (y * s))
    (hBalance : ((A : ℚ) / (D : ℚ)) *
      ((((Q : ℚ) + 1) / (Q : ℚ)) * (((y : ℚ) + 1) / (y : ℚ)) *
        (((r : ℚ) + 1) / (r : ℚ))) = 2) :
    A < 2 * D ∧ r ≤ 3 * A ∧ Q ≤ 1476 * D ^ 2 * s :=
  eleven_three_tail_cross_product_bound hA hQ hs hBelow hSeed
    (eleven_three_tail_cross_product_of_balance hD hQ (by omega) hr hSeed hBalance)

/-- Cancel the common binary power in the cross product. The upper bound
needs only one copy of that power. -/
theorem eleven_three_tail_bound_of_factored_den {A D D₀ Q y r s w k : ℕ}
    (hA : 0 < A) (hQ : 0 < Q) (hs : 0 < s)
    (hBelow : r + 1 ≤ y) (hSeed : 1 + Q = 122 * (y * s))
    (hEq : 2 * D * r * Q = A * (r + 1) * (Q + (1 + 122 * s)))
    (hDen : D = D₀ * 2 ^ (w + 1)) (hSucc : r + 1 = k * 2 ^ w) :
    Q ≤ 1476 * 2 ^ (w + 2) * D₀ ^ 2 * s := by
  obtain ⟨hAHi, hrHi, _⟩ := eleven_three_tail_cross_product_bound hA hQ hs hBelow hSeed hEq
  have hPow : 0 < (2 : ℕ) ^ w := Nat.pow_pos (by decide)
  have hk : 0 < k := Nat.pos_of_mul_pos_right (hSucc ▸ (show 0 < r + 1 by omega))
  let c := 1 + 122 * s
  have hc : 0 < c := by dsimp only [c]; omega
  have hCross : 4 * D₀ * r * Q = A * k * (Q + c) := Nat.eq_of_mul_eq_mul_right hPow (calc
    (4 * D₀ * r * Q) * 2 ^ w = 2 * D * r * Q := by rw [hDen, pow_succ]; ring
    _ = A * (r + 1) * (Q + c) := hEq
    _ = (A * k * (Q + c)) * 2 ^ w := by rw [hSucc]; ring)
  let t := 4 * D₀ * r
  let B := A * k
  have hCoeff : B < t := Nat.lt_of_mul_lt_mul_right (calc
    B * Q < B * (Q + c) := Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right hc)
      (Nat.mul_pos hA hk)
    _ = t * Q := hCross.symm)
  have hReduced : (t - B) * Q = B * c := Nat.add_left_cancel (calc
    B * Q + (t - B) * Q = (B + (t - B)) * Q := by rw [Nat.add_mul]
    _ = t * Q := by rw [Nat.add_sub_of_le hCoeff.le]
    _ = B * (Q + c) := hCross
    _ = B * Q + B * c := Nat.mul_add _ _ _)
  have hBnd : Q ≤ B * c := hReduced ▸ Nat.le_mul_of_pos_left Q (Nat.sub_pos_of_lt hCoeff)
  have hkHi : k ≤ 12 * D₀ := Nat.le_of_mul_le_mul_right (calc
    k * 2 ^ w = r + 1 := hSucc.symm
    _ ≤ 6 * D := by omega
    _ = (12 * D₀) * 2 ^ w := by rw [hDen, pow_succ]; ring) hPow
  have hACap : A ≤ 2 ^ (w + 2) * D₀ := hAHi.le.trans_eq (by
    rw [hDen, pow_add (2 : ℕ) w 1, pow_add (2 : ℕ) w 2]
    ring)
  have hcHi : c ≤ 123 * s := by dsimp only [c]; omega
  calc
    _ ≤ B * c := hBnd
    _ ≤ (2 ^ (w + 2) * D₀) * (12 * D₀) * (123 * s) :=
      Nat.mul_le_mul (Nat.mul_le_mul hACap hkHi) hcHi
    _ = _ := by ring

#print axioms eleven_three_tail_cross_product_bound
#print axioms eleven_three_tail_cross_product_of_balance
#print axioms eleven_three_tail_bound_of_balance
#print axioms eleven_three_tail_bound_of_factored_den

end OMA.Erdos1052Z11SingleElevenThreeTailBound
