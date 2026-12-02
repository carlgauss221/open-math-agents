import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11NineSophieCleanTripleArithmetic

set_option Elab.async false

private theorem cofactor_pos_of_succ {p k a : ℕ} (h : p + 1 = 2 * 11 ^ k * a) : 0 < a :=
  Nat.pos_of_ne_zero (fun hZero => by simp [hZero] at h)

private theorem eleven_power_dvd_succ {p k a b : ℕ}
    (h : p + 1 = 2 * 11 ^ k * a) (hb : b ≤ k) : (11 : ℕ) ^ b ∣ p + 1 := by
  rw [h, Nat.mul_comm 2 (11 ^ k), Nat.mul_assoc]
  exact (pow_dvd_pow 11 hb).trans (dvd_mul_right _ _)

private theorem factor_le_of_weight_le {p k a b : ℕ}
    (h : p + 1 = 2 * 11 ^ k * a) (hb : k ≤ b) : p ≤ 2 * 11 ^ b * a := calc
  p ≤ p + 1 := Nat.le_succ _
  _ = 2 * 11 ^ k * a := h
  _ ≤ _ := Nat.mul_le_mul_right a
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hb))

private theorem mul_modEq_one_of_dvd_succ {M q r : ℕ}
    (hq : M ∣ q + 1) (hr : M ∣ r + 1) : q * r ≡ 1 [MOD M] := by
  apply Nat.ModEq.add_right_cancel' (q + r + 1)
  calc
    q * r + (q + r + 1) = (q + 1) * (r + 1) := by ring
    _ ≡ 0 [MOD M] := by simpa using hq.modEq_zero_nat.mul hr.modEq_zero_nat
    _ ≡ (q + 1) + (r + 1) [MOD M] := by simpa using
      (hq.modEq_zero_nat.add hr.modEq_zero_nat).symm
    _ = 1 + (q + r + 1) := by ring

/-- Two residue gaps and a size lower bound rule out a small product of
the ordinary successor cofactors of three clean factors. -/
theorem clean_sophie_triple_exceeds_cofactor_cap {R c p q r j k l A D F L J C : ℕ}
    (hc : c = 1 ∨ c = 5) (hRaw : R = c * p * q * r)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hp1 : p + 1 = 2 * 11 ^ j * A) (hq1 : q + 1 = 2 * 11 ^ k * D)
    (hr1 : r + 1 = 2 * 11 ^ l * F)
    (hj : j ≤ 3) (hL : 1 ≤ L) (hJ : 1 ≤ J)
    (hLow : 10 * 11 ^ 3 * C < R % 11 ^ L)
    (hHigh : R % 11 ^ J + 20 * 11 ^ (3 + L - 1) * C < 11 ^ J)
    (hBig : 40 * 11 ^ (3 + (L - 1) + (J - 1)) * C < R) :
    C < A * D * F := by
  by_contra h
  have hCap : A * D * F ≤ C := Nat.le_of_not_gt h
  have hD : 0 < D := cofactor_pos_of_succ hq1
  have hF : 0 < F := cofactor_pos_of_succ hr1
  have hcPos : 0 < c := by omega
  have hcLe : c ≤ 5 := by omega
  have hpLe := factor_le_of_weight_le hp1 hj
  have hcP : c * p ≤ 10 * 11 ^ 3 * A := calc
    c * p ≤ 5 * (2 * 11 ^ 3 * A) := Nat.mul_le_mul hcLe hpLe
    _ = 10 * 11 ^ 3 * A := by ring
  have hSplit : k ≤ L - 1 ∨ l ≤ L - 1 := by
    by_cases hk : k ≤ L - 1
    · exact Or.inl hk
    apply Or.inr
    by_contra hl
    have hLk : L ≤ k := by
      rw [← Nat.sub_add_cancel hL]
      exact Nat.lt_of_not_ge hk
    have hLl : L ≤ l := by
      rw [← Nat.sub_add_cancel hL]
      exact Nat.lt_of_not_ge hl
    have hProduct : R ≡ c * p [MOD 11 ^ L] := by
      rw [hRaw]
      simpa only [Nat.mul_assoc, Nat.mul_one] using
        (mul_modEq_one_of_dvd_succ
          (eleven_power_dvd_succ hq1 hLk) (eleven_power_dvd_succ hr1 hLl)).mul_left (c * p)
    have hACap : A ≤ C := (Nat.le_mul_of_pos_right A hD).trans
      ((Nat.le_mul_of_pos_right (A * D) hF).trans hCap)
    have hResidue : R % 11 ^ L ≤ 10 * 11 ^ 3 * C := calc
      _ = (c * p) % 11 ^ L := hProduct
      _ ≤ c * p := Nat.mod_le _ _
      _ ≤ 10 * 11 ^ 3 * A := hcP
      _ ≤ _ := Nat.mul_le_mul_left _ hACap
    exact hLow.not_ge hResidue
  have hImpossible {s t a b U V : ℕ}
      (hProd : R = c * p * s * t) (hs : 0 < s)
      (hs1 : s + 1 = 2 * 11 ^ a * U) (ht1 : t + 1 = 2 * 11 ^ b * V)
      (hCap' : A * U * V ≤ C) (ha : a ≤ L - 1) : False := by
    have hsLe := factor_le_of_weight_le hs1 ha
    have hVU : A * U ≤ C :=
      (Nat.le_mul_of_pos_right (A * U) (cofactor_pos_of_succ ht1)).trans hCap'
    have hcpS : c * p * s ≤ 20 * 11 ^ (3 + L - 1) * C := calc
      _ ≤ (10 * 11 ^ 3 * A) * (2 * 11 ^ (L - 1) * U) := Nat.mul_le_mul hcP hsLe
      _ = 20 * 11 ^ (3 + L - 1) * (A * U) := by
        rw [show 3 + L - 1 = 3 + (L - 1) by omega, pow_add]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ hVU
    have hb : b ≤ J - 1 := by
      by_contra hn
      have hJb : J ≤ b := by
        rw [← Nat.sub_add_cancel hJ]
        exact Nat.lt_of_not_ge hn
      have hDiv : (11 : ℕ) ^ J ∣ R + c * p * s := by
        rw [hProd, ← Nat.mul_succ]
        exact dvd_mul_of_dvd_right (eleven_power_dvd_succ ht1 hJb) _
      have hResidueDiv : (11 : ℕ) ^ J ∣ R % 11 ^ J + c * p * s :=
        Nat.modEq_zero_iff_dvd.mp (((Nat.mod_modEq R _).add_right _).trans hDiv.modEq_zero_nat)
      have hProdPos : 0 < c * p * s := Nat.mul_pos (Nat.mul_pos hcPos hp) hs
      have hResiduePos : 0 < R % 11 ^ J + c * p * s := by omega
      exact ((Nat.add_le_add_left hcpS _).trans_lt hHigh).not_ge
        (Nat.le_of_dvd hResiduePos hResidueDiv)
    have htLe := factor_le_of_weight_le ht1 hb
    have hFull : R ≤ 40 * 11 ^ (3 + (L - 1) + (J - 1)) * C := calc
      R = c * p * s * t := hProd
      _ ≤ (10 * 11 ^ 3 * A) * (2 * 11 ^ (L - 1) * U) *
          (2 * 11 ^ (J - 1) * V) := Nat.mul_le_mul (Nat.mul_le_mul hcP hsLe) htLe
      _ = 40 * 11 ^ (3 + (L - 1) + (J - 1)) * (A * U * V) := by
        rw [pow_add, pow_add]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ hCap'
    exact hBig.not_ge hFull
  rcases hSplit with hk | hl
  · exact hImpossible hRaw hq hq1 hr1 hCap hk
  · exact hImpossible (hRaw.trans (Nat.mul_right_comm _ _ _)) hr hr1 hq1
      (by simpa only [Nat.mul_right_comm A D F] using hCap) hl

#print axioms clean_sophie_triple_exceeds_cofactor_cap

end OMA.Erdos1052Z11NineSophieCleanTripleArithmetic
