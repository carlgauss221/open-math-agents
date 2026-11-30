import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11TripleBinarySupplierContradiction

set_option maxRecDepth 16000
set_option exponentiation.threshold 4200

private theorem lane_weight_bounds {p r k w : ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hLane : p + 1 = k * r)
    (hVal : 2 ^ w ∣ r + 1) :
    2 ^ w ≤ p ∧ 2 ^ w * (k + 1) ≤ 8 * p := by
  have hLe := Nat.le_of_dvd (Nat.succ_pos r) hVal
  have hRP : r + 1 ≤ p := by
    have hMul := Nat.mul_le_mul_right r hk
    omega
  have hpPos : 0 < p := (Nat.succ_pos r).trans_le hRP
  refine ⟨hLe.trans hRP, ?_⟩
  calc
    _ ≤ (2 * r) * (2 * k) :=
      Nat.mul_le_mul (hLe.trans (by omega)) (by omega)
    _ = 4 * (k * r) := by ring
    _ = 4 * (p + 1) := by rw [hLane]
    _ ≤ 4 * (2 * p) := Nat.mul_le_mul_left _ (by omega)
    _ = 8 * p := by ring

private theorem lane_weight_ge {m a b c p q r : ℕ}
    (hBudget : m ≤ a + b + c + 1258)
    (hp : 2 ^ 4050 ≤ p) (hq : 2 ^ b ≤ q) (hr : 2 ^ c ≤ r)
    (hTriple : p * q * r < 2 ^ (m + 1)) : 1270 ≤ a := by
  have hPow : (2 : ℕ) ^ (4050 + b + c) ≤ p * q * r := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr
  have hExp := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (hPow.trans_lt hTriple)
  omega

private theorem lane_neg_mod {L p r k w : ℕ}
    (hW : L ≤ w) (hLane : p + 1 = k * r) (hVal : 2 ^ w ∣ r + 1) :
    (p : ZMod (2 ^ L)) = -((k + 1 : ℕ) : ZMod (2 ^ L)) := by
  have hR : (2 : ℕ) ^ L ∣ r + 1 := (Nat.pow_dvd_pow 2 hW).trans hVal
  have hEq : p + (k + 1) = k * (r + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hDvd : (2 : ℕ) ^ L ∣ p + (k + 1) := hEq ▸ dvd_mul_of_dvd_right hR k
  have hZero := (ZMod.natCast_eq_zero_iff (p + (k + 1)) (2 ^ L)).mpr hDvd
  exact eq_neg_of_add_eq_zero_left (by simpa only [Nat.cast_add] using hZero)

/-- Three large binary seed primes cannot each supply a factor with the stated
total binary successor valuation. -/
theorem triple_binary_supplier_contradiction {m d p₁ p₂ p₃ r₁ r₂ r₃ k₁ k₂ k₃ w₁ w₂ w₃ : ℕ}
    (hm : 5006 ≤ m) (hBudget : m ≤ w₁ + w₂ + w₃ + 1258) (hd : 0 < d)
    (hEq : 2 ^ m + 1 = d * p₁ * p₂ * p₃)
    (hp₁ : 2 ^ 4050 ≤ p₁) (hp₂ : 2 ^ 4050 ≤ p₂) (hp₃ : 2 ^ 4050 ≤ p₃)
    (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (hr₃ : 2 ≤ r₃)
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (hk₃ : 2 ≤ k₃)
    (hLane₁ : p₁ + 1 = k₁ * r₁) (hLane₂ : p₂ + 1 = k₂ * r₂) (hLane₃ : p₃ + 1 = k₃ * r₃)
    (hVal₁ : 2 ^ w₁ ∣ r₁ + 1) (hVal₂ : 2 ^ w₂ ∣ r₂ + 1) (hVal₃ : 2 ^ w₃ ∣ r₃ + 1) : False := by
  obtain ⟨hW₁, hC₁⟩ := lane_weight_bounds hr₁ hk₁ hLane₁ hVal₁
  obtain ⟨hW₂, hC₂⟩ := lane_weight_bounds hr₂ hk₂ hLane₂ hVal₂
  obtain ⟨hW₃, hC₃⟩ := lane_weight_bounds hr₃ hk₃ hLane₃ hVal₃
  have hSeedLt : (2 : ℕ) ^ m + 1 < 2 ^ (m + 1) := calc
    _ < (2 : ℕ) ^ m + 2 ^ m := Nat.add_lt_add_left
      (Nat.one_lt_pow (by omega) (by decide)) _
    _ = (2 : ℕ) ^ m * 2 := (Nat.mul_two _).symm
    _ = _ := (pow_succ _ _).symm
  have hTriple : p₁ * p₂ * p₃ < (2 : ℕ) ^ (m + 1) := calc
    _ ≤ d * (p₁ * p₂ * p₃) := Nat.le_mul_of_pos_left _ hd
    _ = (2 : ℕ) ^ m + 1 := by rw [hEq]; ac_rfl
    _ < _ := hSeedLt
  have hw₁ : 1270 ≤ w₁ := lane_weight_ge hBudget hp₁ hW₂ hW₃ hTriple
  have hBudget₂ : m ≤ w₂ + w₁ + w₃ + 1258 := by omega
  have hBudget₃ : m ≤ w₃ + w₁ + w₂ + 1258 := by omega
  have hw₂ : 1270 ≤ w₂ := lane_weight_ge hBudget₂ hp₂ hW₁ hW₃ (calc
    p₂ * p₁ * p₃ = p₁ * p₂ * p₃ := by ac_rfl
    _ < _ := hTriple)
  have hw₃ : 1270 ≤ w₃ := lane_weight_ge hBudget₃ hp₃ hW₁ hW₂ (calc
    p₃ * p₁ * p₂ = p₁ * p₂ * p₃ := by ac_rfl
    _ < _ := hTriple)
  let W := w₁ + w₂ + w₃
  let C := d * (k₁ + 1) * (k₂ + 1) * (k₃ + 1)
  have hScaled : (2 : ℕ) ^ W * C < 2 ^ W * 2 ^ 1268 := calc
    _ = d * ((2 ^ w₁ * (k₁ + 1)) * (2 ^ w₂ * (k₂ + 1)) * (2 ^ w₃ * (k₃ + 1))) := by
      simp only [W, C, pow_add]
      ac_rfl
    _ ≤ d * ((8 * p₁) * (8 * p₂) * (8 * p₃)) :=
      Nat.mul_le_mul_left d (Nat.mul_le_mul (Nat.mul_le_mul hC₁ hC₂) hC₃)
    _ = 2 ^ 9 * (2 ^ m + 1) := by rw [hEq]; ring
    _ < 2 ^ 9 * 2 ^ (m + 1) := Nat.mul_lt_mul_of_pos_left hSeedLt (by decide)
    _ = 2 ^ (9 + (m + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (W + 1268) := Nat.pow_le_pow_right (by decide) (by dsimp [W]; omega)
    _ = _ := pow_add _ _ _
  have hC : C < 2 ^ 1268 := Nat.lt_of_mul_lt_mul_left hScaled
  let Q := (2 : ℕ) ^ 1270
  have hSmall : C + 1 < Q := (Nat.succ_le_of_lt hC).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by decide))
  have hmQ : 1270 ≤ m := (by decide : 1270 ≤ 5006).trans hm
  have hMZ : (((2 : ℕ) ^ m : ℕ) : ZMod Q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 hmQ)
  have hZ₁ : (p₁ : ZMod Q) = -((k₁ + 1 : ℕ) : ZMod Q) := lane_neg_mod hw₁ hLane₁ hVal₁
  have hZ₂ : (p₂ : ZMod Q) = -((k₂ + 1 : ℕ) : ZMod Q) := lane_neg_mod hw₂ hLane₂ hVal₂
  have hZ₃ : (p₃ : ZMod Q) = -((k₃ + 1 : ℕ) : ZMod Q) := lane_neg_mod hw₃ hLane₃ hVal₃
  have hSigned : (1 : ZMod Q) = -(C : ZMod Q) := by
    have hCast := congrArg (fun t : ℕ => (t : ZMod Q)) hEq
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, hMZ, zero_add, hZ₁, hZ₂, hZ₃,
      mul_neg, neg_mul, neg_neg, C] using hCast
  have hZero : ((C + 1 : ℕ) : ZMod Q) = 0 := by
    rw [Nat.cast_add, Nat.cast_one]
    calc
      (C : ZMod Q) + 1 = (C : ZMod Q) + -(C : ZMod Q) :=
        congrArg (fun t : ZMod Q => (C : ZMod Q) + t) hSigned
      _ = 0 := add_neg_cancel _
  exact (not_le_of_gt hSmall) (Nat.le_of_dvd (Nat.succ_pos C) ((ZMod.natCast_eq_zero_iff _ _).mp hZero))

end OMA.Erdos1052Z11TripleBinarySupplierContradiction
