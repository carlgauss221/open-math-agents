import Mathlib.Algebra.Order.Ring.Nat

namespace OMA.Erdos1052Z11SoleBinarySourceObstruction

/-- A binary budget bounds the residue of a putative seed supplier of the large successor. -/
theorem binary_seed_quotient_cannot_supply_large_successor_of_budget {g m d p r : ℕ}
    (hm : 2 * g + 3 ≤ m) (hdPos : 0 < d) (hDsmall : 1 + d < 2 ^ (g + 2))
    (hBinary : d * p = 2 ^ m + 1) (hr : 0 < r) (hR : 2 ^ (m - g) ∣ r + 1) :
    ¬ r ∣ p + 1 := by
  rintro ⟨k, hk⟩
  let K := (2 : ℕ) ^ (m - g)
  have hPowBig : (2 : ℕ) ^ (g + 2) ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hRLower : K ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hR
  have hRDouble : K ≤ 2 * r := by omega
  have hFactor : d * k * r = 2 ^ m + 1 + d := calc
    _ = d * (r * k) := by ac_rfl
    _ = d * (p + 1) := by rw [← hk]
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hBinary]
  have hTotal : (2 : ℕ) ^ m + 1 + d < 2 ^ (m + 1) := calc
    _ = 2 ^ m + (1 + d) := Nat.add_assoc _ _ _
    _ < 2 ^ m + 2 ^ m := Nat.add_lt_add_left (hDsmall.trans_le hPowBig) _
    _ = 2 ^ m * 2 := (Nat.mul_two _).symm
    _ = _ := (pow_succ _ _).symm
  have hProductLt : d * k < (2 : ℕ) ^ (g + 2) := by
    apply Nat.lt_of_mul_lt_mul_right (a := K)
    calc
      _ ≤ d * k * (2 * r) := Nat.mul_le_mul_left _ hRDouble
      _ = 2 * (d * k * r) := by ac_rfl
      _ < 2 * 2 ^ (m + 1) := Nat.mul_lt_mul_of_pos_left (hFactor.symm ▸ hTotal) Nat.zero_lt_two
      _ = 2 ^ (m + 2) := (Nat.mul_comm _ _).trans (pow_succ _ _).symm
      _ = 2 ^ ((g + 2) + (m - g)) := congrArg (fun t : ℕ => (2 : ℕ) ^ t) (by omega)
      _ = _ := pow_add _ _ _
  have hExpanded : d * k * (r + 1) = 2 ^ m + (1 + d + d * k) := by
    rw [Nat.mul_add, Nat.mul_one, hFactor]
    ac_rfl
  have hPowDiv : K ∣ (2 : ℕ) ^ m := pow_dvd_pow 2 (Nat.sub_le _ _)
  have hResidueDvd : K ∣ 1 + d + d * k := by
    apply (Nat.dvd_add_iff_right hPowDiv).mpr
    rw [← hExpanded]
    exact hR.mul_left (d * k)
  have hResidueLt : 1 + d + d * k < K := calc
    _ < 2 ^ (g + 2) + 2 ^ (g + 2) := Nat.add_lt_add hDsmall hProductLt
    _ = 2 ^ (g + 2) * 2 := (Nat.mul_two _).symm
    _ = 2 ^ (g + 3) := (pow_succ _ _).symm
    _ ≤ K := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact hResidueLt.not_ge (Nat.le_of_dvd (hdPos.trans_le (by omega)) hResidueDvd)

set_option exponentiation.threshold 1600 in
/-- A large power of two in `r + 1` excludes `r` from the successor of a binary seed quotient. -/
theorem binary_seed_quotient_cannot_supply_large_successor {m d p r : ℕ}
    (hm : 5006 ≤ m) (hdPos : 0 < d) (hd : d ≤ 5 * 10 ^ 304)
    (hBinary : d * p = 2 ^ m + 1) (hr : 0 < r) (hR : 2 ^ (m - 1386) ∣ r + 1) :
    ¬ r ∣ p + 1 :=
  binary_seed_quotient_cannot_supply_large_successor_of_budget (g := 1386)
    ((by decide : 2 * 1386 + 3 ≤ (5006 : ℕ)).trans hm) hdPos
    ((Nat.add_le_add_left hd 1).trans_lt (by decide +kernel)) hBinary hr hR

end OMA.Erdos1052Z11SoleBinarySourceObstruction
