import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11NineThreeElevenHighCongruences

set_option Elab.async false
set_option exponentiation.threshold 12000

/-- A bounded positive summand determines the residue after cancelling the
eleven power in the sum. -/
theorem cancel_eleven_factor_of_sum {c d V l k cut M cap : ℕ}
    (hEq : c + d = 11 ^ l * V) (hc : (11 : ℕ) ^ k ∣ c)
    (hdPos : 0 < d) (hdCap : d ≤ cap) (hCut : cap < 11 ^ cut) (hExp : cut + M ≤ k) :
    l < cut ∧ 0 < d / 11 ^ l ∧ d / 11 ^ l ≤ cap / 11 ^ l ∧
      V ≡ d / 11 ^ l [MOD 11 ^ M] := by
  have hl : l < cut := by
    by_contra hNot
    have hcCut : (11 : ℕ) ^ cut ∣ c := (pow_dvd_pow 11 (by omega)).trans hc
    have hSumCut : (11 : ℕ) ^ cut ∣ c + d := by
      rw [hEq]
      exact (pow_dvd_pow 11 (show cut ≤ l by omega)).mul_right _
    have hdCut := (Nat.dvd_add_iff_right hcCut).mpr hSumCut
    exact hCut.not_ge ((Nat.le_of_dvd hdPos hdCut).trans hdCap)
  have hcl : (11 : ℕ) ^ l ∣ c := (pow_dvd_pow 11 (by omega)).trans hc
  have hSuml : (11 : ℕ) ^ l ∣ c + d := by
    rw [hEq]
    exact dvd_mul_right _ _
  have hdl := (Nat.dvd_add_iff_right hcl).mpr hSuml
  have hPowPos : 0 < (11 : ℕ) ^ l := Nat.pow_pos (by decide)
  have hQuotient : (11 : ℕ) ^ l * (d / 11 ^ l) = d := Nat.mul_div_cancel' hdl
  have hcLarge : (11 : ℕ) ^ (l + M) ∣ c := (pow_dvd_pow 11 (by omega)).trans hc
  have hMod : (11 : ℕ) ^ l * V ≡ 11 ^ l * (d / 11 ^ l) [MOD 11 ^ l * 11 ^ M] := by
    rw [← pow_add (11 : ℕ) l M, ← hEq, hQuotient]
    simpa only [Nat.zero_add] using hcLarge.modEq_zero_nat.add_right d
  exact ⟨hl, Nat.div_pos (Nat.le_of_dvd hdPos hdl) hPowPos,
    Nat.div_le_div_right hdCap, Nat.ModEq.mul_left_cancel' hPowPos.ne' hMod⟩

private theorem cofactor_pos_of_successor {u a b : ℕ} (h : u + 1 = a * b) : 0 < b :=
  Nat.pos_of_ne_zero (fun hb => by simp [hb] at h)

/-- A high weight at both idle eleven factors leaves small positive
coefficients modulo the 1500th power of eleven. -/
theorem three_eleven_high_congruence_both_idle {y r A F w l h j : ℕ}
    (hyPos : 0 < y) (hCap : A * F ≤ 10 ^ 508)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hr : r + 1 = 2 ^ w * 11 ^ l * F)
    (hScout : 2000 ≤ h ∧ j = 0 ∧ (11 : ℕ) ^ h ∣ 122 * y - 1) :
    ∃ x v : ℕ, 0 < x ∧ x ≤ 244 * 10 ^ 508 + 123 ∧
      0 < v ∧ v ≤ 244 * 10 ^ 508 + 123 ∧ x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ 1500] := by
  obtain ⟨hWeight, hj, hDiv⟩ := hScout
  have hy0 : y + 1 = 2 * A * r := by simpa only [hj, pow_zero, mul_one] using hy
  have hA : 0 < A := by
    by_contra hNot
    simp [show A = 0 by omega] at hy0
  have hF := cofactor_pos_of_successor hr
  let c : ℕ := 122 * y - 1
  let d : ℕ := 244 * A + 123
  let x : ℕ := 244 * A * F
  have hyLower : 1 ≤ 122 * y := Nat.mul_pos (by decide) hyPos
  have hEq : c + d = (11 : ℕ) ^ l * (x * 2 ^ w) := calc
    _ = 122 * (y + 1) + 244 * A := by dsimp only [c, d]; omega
    _ = 244 * A * (r + 1) := by rw [hy0]; ring
    _ = _ := by rw [hr]; dsimp only [x]; ring
  have hACap := (Nat.le_mul_of_pos_right A hF).trans hCap
  have hdPos : 0 < d := Nat.add_pos_right _ (by decide)
  have hdCap : d ≤ 244 * 10 ^ 508 + 123 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 244 hACap) 123
  have hxPos : 0 < x := Nat.mul_pos (Nat.mul_pos (by decide) hA) hF
  have hxCap : x ≤ 244 * 10 ^ 508 + 123 := calc
    x = 244 * (A * F) := by dsimp only [x]; rw [Nat.mul_assoc]
    _ ≤ 244 * 10 ^ 508 := Nat.mul_le_mul_left _ hCap
    _ ≤ _ := Nat.le_add_right _ _
  obtain ⟨_, hvPos, hvCap, hCong⟩ :=
    cancel_eleven_factor_of_sum (cut := 500) (M := 1500) hEq hDiv hdPos hdCap
      (by decide +kernel) (by omega)
  exact ⟨x, d / 11 ^ l, hxPos, hxCap, hvPos, hvCap.trans (Nat.div_le_self _ _), hCong⟩

/-- A small idle eleven weight yields small positive coefficients modulo
the 7000th power of eleven. -/
theorem three_eleven_high_congruence_small_idle {y t r A D F w l h j k : ℕ}
    (htPos : 0 < t) (hCap : A * D * F ≤ 10 ^ 508)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (ht : t + 1 = 2 * 11 ^ h * D)
    (hr : r + 1 = 2 ^ w * 11 ^ l * F)
    (hScout : h < 2000 ∧ j + h ≤ 1999 ∧ 23002 ≤ k ∧ (11 : ℕ) ^ k ∣ 122 * y * t + 1) :
    ∃ x v : ℕ, 0 < x ∧ x ≤ 732 * 10 ^ 508 * 11 ^ 1999 ∧
      0 < v ∧ v ≤ 732 * 10 ^ 508 * 11 ^ 1999 ∧ x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ 7000] := by
  obtain ⟨_, hWeight, hk, hDiv⟩ := hScout
  have hA : 0 < A := by
    by_contra hNot
    simp [show A = 0 by omega] at hy
  have hF := cofactor_pos_of_successor hr
  let a : ℕ := 11 ^ j * A
  let c : ℕ := 122 * y * t + 1
  let d : ℕ := 122 * t * (2 * a + 1) - 1
  let x : ℕ := 244 * a * t * F
  have haPos : 0 < a := Nat.mul_pos (Nat.pow_pos (by decide)) hA
  have hBeforeSub : 1 < 122 * t * (2 * a + 1) := calc
    1 < (122 : ℕ) := by decide
    _ ≤ 122 * t := Nat.le_mul_of_pos_right _ htPos
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hdPos : 0 < d := by dsimp only [d]; omega
  have hdSucc : d + 1 = 122 * t * (2 * a + 1) := Nat.sub_add_cancel hBeforeSub.le
  have hyA : y + 1 = 2 * a * r := by rw [hy]; dsimp only [a]; ring
  have hEq : c + d = (11 : ℕ) ^ l * (x * 2 ^ w) := calc
    _ = 122 * y * t + (d + 1) := by dsimp only [c]; ac_rfl
    _ = 122 * t * (y + 1) + 244 * a * t := by rw [hdSucc]; ring
    _ = 244 * a * t * (r + 1) := by rw [hyA]; ring
    _ = _ := by rw [hr]; dsimp only [x]; ring
  have htCap : t ≤ 2 * 11 ^ h * D := (Nat.le_succ t).trans_eq ht
  have hAD := (Nat.le_mul_of_pos_right (A * D) hF).trans hCap
  have hPower : (11 : ℕ) ^ (j + h) ≤ 11 ^ 1999 :=
    Nat.pow_le_pow_right (by decide) hWeight
  have hdCap : d ≤ 732 * 10 ^ 508 * 11 ^ 1999 := calc
    d ≤ 122 * t * (2 * a + 1) := Nat.sub_le _ _
    _ ≤ 122 * (2 * 11 ^ h * D) * (3 * a) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ htCap) (by omega)
    _ = 732 * (A * D) * 11 ^ (j + h) := by dsimp only [a]; rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hAD) hPower
  have hxPos : 0 < x := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) haPos) htPos) hF
  have hxCap : x ≤ 732 * 10 ^ 508 * 11 ^ 1999 := calc
    x ≤ 244 * a * (2 * 11 ^ h * D) * F :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htCap)
    _ = 488 * (A * D * F) * 11 ^ (j + h) := by dsimp only [a]; rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 488 ≤ 732) hCap) hPower
  obtain ⟨_, hvPos, hvCap, hCong⟩ :=
    cancel_eleven_factor_of_sum (cut := 2500) (M := 7000) hEq hDiv hdPos hdCap
      (by decide +kernel) (by omega)
  exact ⟨x, d / 11 ^ l, hxPos, hxCap, hvPos, hvCap.trans (Nat.div_le_self _ _), hCong⟩

#print axioms cancel_eleven_factor_of_sum
#print axioms three_eleven_high_congruence_both_idle
#print axioms three_eleven_high_congruence_small_idle

end OMA.Erdos1052Z11NineThreeElevenHighCongruences
