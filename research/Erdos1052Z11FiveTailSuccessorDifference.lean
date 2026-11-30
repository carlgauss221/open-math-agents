import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11FiveTailSuccessorDifference

def fiveTailProduct (u v w z x : ℕ) : ℕ := u * v * w * z * x

def fiveTailSuccessorProduct (u v w z x : ℕ) : ℕ :=
  (u + 1) * (v + 1) * (w + 1) * (z + 1) * (x + 1)

/-- The successor excess, written without natural-number subtraction. -/
def fiveTailDifference (u v w z x : ℕ) : ℕ :=
  let d₂ := u + (v + 1)
  let d₃ := d₂ * (w + 1) + u * v
  let d₄ := d₃ * (z + 1) + u * v * w
  d₄ * (x + 1) + u * v * w * z

theorem five_tail_successor_product_eq_add_difference (u v w z x : ℕ) :
    fiveTailSuccessorProduct u v w z x =
      fiveTailProduct u v w z x + fiveTailDifference u v w z x := by
  simp only [fiveTailSuccessorProduct, fiveTailProduct, fiveTailDifference]
  ring

theorem five_tail_difference_eq_sub (u v w z x : ℕ) :
    fiveTailDifference u v w z x =
      fiveTailSuccessorProduct u v w z x - fiveTailProduct u v w z x := by
  rw [five_tail_successor_product_eq_add_difference]
  omega

theorem five_tail_difference_pos (u v w z x : ℕ) :
    0 < fiveTailDifference u v w z x := by
  unfold fiveTailDifference
  positivity

/-- The five size cutoffs give an integral upper bound on the successor excess. -/
theorem five_tail_difference_lt_bound {u v w z x : ℕ}
    (hu : u < 481 * 10 ^ 26) (hv : v < 851 * 10 ^ 27) (hw : w < 201 * 10 ^ 29)
    (hz : z < 2 * 10 ^ 37 + 3) (hx : x < 10 ^ 72) :
    fiveTailDifference u v w z x < 10 ^ 171 := by
  calc
    _ ≤ fiveTailDifference (481 * 10 ^ 26) (851 * 10 ^ 27) (201 * 10 ^ 29)
        (2 * 10 ^ 37 + 3) (10 ^ 72) := by
      simp only [fiveTailDifference]
      gcongr
    _ < _ := by decide +kernel

theorem five_tail_successor_ratio {u v w z x : ℕ}
    (hPos : 0 < fiveTailProduct u v w z x) :
    (fiveTailSuccessorProduct u v w z x : ℚ) / fiveTailProduct u v w z x =
      1 + (fiveTailDifference u v w z x : ℚ) / fiveTailProduct u v w z x := by
  have hRatPos : 0 < (fiveTailProduct u v w z x : ℚ) := Nat.cast_pos.mpr hPos
  rw [five_tail_successor_product_eq_add_difference, Nat.cast_add, add_div, div_self hRatPos.ne']

#print axioms five_tail_successor_product_eq_add_difference
#print axioms five_tail_difference_eq_sub
#print axioms five_tail_difference_pos
#print axioms five_tail_difference_lt_bound
#print axioms five_tail_successor_ratio

end OMA.Erdos1052Z11FiveTailSuccessorDifference
