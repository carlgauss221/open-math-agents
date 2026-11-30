import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11TwelveRoundedBlockBound

set_option exponentiation.threshold 512
set_option maxRecDepth 10000

/-- A scaled upper bound for both remaining comparisons, checked at the lower endpoint. -/
def roundedYBlockSafe (Q hi lo : ℕ) : Prop :=
  let L : ℕ := 52 * 10 ^ 28
  let K : ℕ := 5 * 10 ^ 59
  (hi * (lo + 1) + lo) * (L + 1) ^ 3 < 2 * Q * lo * L ^ 3 ∧
    (hi * (lo + 2) + 2 * lo) * (K + 1) ^ 2 < 2 * Q * lo * K ^ 2

instance (Q hi lo : ℕ) : Decidable (roundedYBlockSafe Q hi lo) := by
  unfold roundedYBlockSafe
  infer_instance

private theorem cross_mono {a b c lo y : ℕ} (hLo : lo ≤ y)
    (h : a * lo + c < b * lo) : a * y + c < b * y := by
  have hab : a ≤ b := by
    by_contra hba
    have hOrder : b ≤ a := (lt_of_not_ge hba).le
    exact (not_lt_of_ge ((Nat.mul_le_mul_right lo hOrder).trans
      (by omega : a * lo ≤ a * lo + c))) h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLo
  calc
    a * (lo + d) + c = (a * lo + c) + a * d := by ring
    _ < b * lo + a * d := Nat.add_lt_add_right h _
    _ ≤ b * lo + b * d := Nat.add_le_add_left (Nat.mul_le_mul_right d hab) _
    _ = b * (lo + d) := by ring

private theorem rounded_cross_mono {hi c e f g lo y : ℕ} (hLo : lo ≤ y)
    (h : (hi * (lo + c) + e * lo) * f < g * lo) :
    (hi * (y + c) + e * y) * f < g * y := by
  have hLinear : (hi + e) * f * lo + hi * c * f < g * lo := by
    calc
      _ = (hi * (lo + c) + e * lo) * f := by ring
      _ < _ := h
  calc
    _ = (hi + e) * f * y + hi * c * f := by ring
    _ < _ := cross_mono hLo hLinear

/-- A ceiling of the product by the next prime's weight adds at most one unit. -/
theorem rounded_next_mul_le (hi y : ℕ) :
    (hi + (hi + y - 1) / y) * y ≤ hi * (y + 1) + y := by
  calc
    (hi + (hi + y - 1) / y) * y = hi * y + (hi + y - 1) / y * y := Nat.add_mul _ _ _
    _ ≤ hi * y + (hi + y - 1) := Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
    _ ≤ hi * y + (hi + y) := Nat.add_le_add_left (Nat.sub_le _ _) _
    _ = hi * (y + 1) + y := by ring

/-- The lower endpoint checks apply to every eligible ninth prime in the block. -/
theorem rounded_y_checks_of_lower {Q hi lo y q k : ℕ}
    (hy : 0 < y) (hLo : lo ≤ y) (hk : y + 1 ≤ k)
    (hRound : q * y ≤ hi * (y + 1) + y) (hSafe : roundedYBlockSafe Q hi lo) :
    let L : ℕ := 52 * 10 ^ 28
    let K : ℕ := 5 * 10 ^ 59
    q * (L + 1) ^ 3 < 2 * Q * L ^ 3 ∧ q * (k + 1) * (K + 1) ^ 2 < 2 * Q * k * K ^ 2 := by
  let L : ℕ := 52 * 10 ^ 28
  let K : ℕ := 5 * 10 ^ 59
  have hkPos : 0 < k := (Nat.succ_pos y).trans_le hk
  have hProd : (y + 1) * (k + 1) ≤ (y + 2) * k := by
    calc
      _ = y * k + k + (y + 1) := by ring
      _ ≤ y * k + k + k := Nat.add_le_add_left hk _
      _ = _ := by ring
  have hBound : q * y * (k + 1) ≤ (hi * (y + 2) + 2 * y) * k := by
    calc
      _ ≤ (hi * (y + 1) + y) * (k + 1) := Nat.mul_le_mul_right _ hRound
      _ = hi * ((y + 1) * (k + 1)) + y * (k + 1) := by ring
      _ ≤ hi * ((y + 2) * k) + y * (2 * k) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hProd) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have hFirst : (hi * (y + 1) + y) * (L + 1) ^ 3 < (2 * Q * L ^ 3) * y := by
    have h : (hi * (lo + 1) + 1 * lo) * (L + 1) ^ 3 < (2 * Q * L ^ 3) * lo := by
      calc
        _ = (hi * (lo + 1) + lo) * (L + 1) ^ 3 := by rw [Nat.one_mul]
        _ < 2 * Q * lo * L ^ 3 := hSafe.1
        _ = _ := by ac_rfl
    simpa only [Nat.one_mul] using rounded_cross_mono hLo h
  have hSecond : (hi * (y + 2) + 2 * y) * (K + 1) ^ 2 < (2 * Q * K ^ 2) * y := by
    have h : (hi * (lo + 2) + 2 * lo) * (K + 1) ^ 2 < (2 * Q * K ^ 2) * lo := by
      calc
        _ < 2 * Q * lo * K ^ 2 := hSafe.2
        _ = _ := by ac_rfl
    exact rounded_cross_mono hLo h
  change q * (L + 1) ^ 3 < 2 * Q * L ^ 3 ∧
    q * (k + 1) * (K + 1) ^ 2 < 2 * Q * k * K ^ 2
  constructor
  · apply (Nat.mul_lt_mul_right hy).mp
    calc
      _ = (q * y) * (L + 1) ^ 3 := by ac_rfl
      _ ≤ (hi * (y + 1) + y) * (L + 1) ^ 3 := Nat.mul_le_mul_right _ hRound
      _ < _ := hFirst
  · apply (Nat.mul_lt_mul_right hy).mp
    calc
      _ = (q * y * (k + 1)) * (K + 1) ^ 2 := by ac_rfl
      _ ≤ ((hi * (y + 2) + 2 * y) * k) * (K + 1) ^ 2 := Nat.mul_le_mul_right _ hBound
      _ = ((hi * (y + 2) + 2 * y) * (K + 1) ^ 2) * k := by ac_rfl
      _ < ((2 * Q * K ^ 2) * y) * k := Nat.mul_lt_mul_of_pos_right hSecond hkPos
      _ = _ := by ac_rfl

end OMA.Erdos1052Z11TwelveRoundedBlockBound
