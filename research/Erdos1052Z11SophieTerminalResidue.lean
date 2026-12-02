import Erdos1052Z11SophieSourceBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieSourceBudget

open private alpha smallBlockCheck blockChecks block_checks small_block_weight
  from Erdos1052Z11SophieSourceBudget

set_option exponentiation.threshold 5500
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

private def terminalBudget : ℕ := 8 * 10 ^ 695 * 11 ^ 260

private def residueCheck (m : ℕ) (negative : Bool) : Bool :=
  let B := block m negative
  decide (10 ^ 45 < B % 11 ^ 45 ∧ 0 < B % 11 ^ 600 ∧ B % 11 ^ 600 + 10 ^ 170 < 11 ^ 600)

private theorem residue_check {m : ℕ} (hm : m = 5314 ∨ m = 5318) (negative : Bool) :
    residueCheck m negative = true := by
  rcases hm with rfl | rfl <;> cases negative <;> decide +kernel

private theorem one_weight_le_44 {B q u t aq au : ℕ}
    (hB : B = q * u * t) (hq : 0 < q) (hu : 0 < u) (ht : t ≤ 10 ^ 45)
    (hqPow : 11 ^ aq ∣ q + 1) (huPow : 11 ^ au ∣ u + 1) (hRes : 10 ^ 45 < B % 11 ^ 45) :
    aq ≤ 44 ∨ au ≤ 44 := by
  by_contra! h
  let M := (11 : ℕ) ^ 45
  have hqDvd : M ∣ q + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 11 (by omega : 45 ≤ aq)) hqPow
  have huDvd : M ∣ u + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 11 (by omega : 45 ≤ au)) huPow
  have hDvd : M ∣ q * u - 1 := by
    have hEq : (q + 1) * u - (u + 1) = q * u - 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [← hEq]
    exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd hqDvd _) huDvd
  obtain ⟨k, hk⟩ := hDvd
  have hQu : q * u = M * k + 1 := by
    rw [← hk, Nat.sub_add_cancel (Nat.mul_pos hq hu)]
  have hBForm : B = M * (k * t) + t := by
    rw [hB, hQu, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have htM : t < M := ht.trans_lt (by decide +kernel)
  have hEq : B % M = t := by
    rw [hBForm, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt htM]
  rw [hEq] at hRes
  exact hRes.not_ge ht

/-- The two remaining binary exponents are incompatible with the
ordinary successor budget when the two-large Sophie block has at most
one small prime in its support. -/
theorem sophie_split_contradiction {m D cap p q u s t a aq au : ℕ} (negative : Bool)
    (hm : m = 5314 ∨ m = 5318) (hD : D ≤ 10 ^ 192) (hCap : cap ≤ 503)
    (hA : block m negative = p * s) (hB : block m (!negative) = q * u * t)
    (hq : 0 < q) (hu : 0 < u) (hs : s ≤ 10 ^ 225) (ht : t ≤ 10 ^ 45)
    (haDvd : 11 ^ a ∣ p + 1) (hqDvd : 11 ^ aq ∣ q + 1) (huDvd : 11 ^ au ∣ u + 1)
    (hAll : block m negative * block m (!negative) < 8 * D * 10 ^ cap * 11 ^ (a + (aq + au))) : False := by
  let A := block m negative
  let B := block m (!negative)
  let X := A * B
  have hRows := block_checks hm negative
  simp only [blockChecks, Bool.and_eq_true] at hRows
  obtain ⟨⟨hSize, hSmallRows⟩, _⟩ := hRows
  have hAB : 10 ^ 799 < A ∧ 10 ^ 1598 < X := of_decide_eq_true hSize
  have hSmall := of_decide_eq_true (List.all_eq_true.mp hSmallRows 5 (by decide : 5 ∈ List.range' 1 5))
  have ha : a ≤ 216 := by
    have h := small_block_weight hA haDvd hSmall.1
      (lt_of_le_of_lt (Nat.add_le_add_left hs _) hSmall.2)
    change a < 217 at h
    omega
  have hResidue : 10 ^ 45 < B % 11 ^ 45 ∧ 0 < B % 11 ^ 600 ∧
      B % 11 ^ 600 + 10 ^ 170 < 11 ^ 600 := of_decide_eq_true (residue_check hm (!negative))
  have hBudget : 8 * D * 10 ^ cap ≤ (8 : ℕ) * 10 ^ 695 := by
    rw [Nat.mul_assoc]
    have hPower : (10 : ℕ) ^ 192 * 10 ^ 503 = 10 ^ 695 := by rw [← Nat.pow_add]
    rw [← hPower]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hD (Nat.pow_le_pow_right (by decide) hCap))
  have hReject (r w lo hi : ℕ) (hW : 0 < w) (hBW : B = r * w * t)
      (hWeights : aq + au = lo + hi) (hLow : lo ≤ 44) (hHighDvd : 11 ^ hi ∣ w + 1) : False := by
    have hX : X < terminalBudget * 11 ^ hi := calc
      _ < 8 * D * 10 ^ cap * 11 ^ (a + (lo + hi)) := by rw [← hWeights]; exact hAll
      _ ≤ 8 * 10 ^ 695 * 11 ^ (260 + hi) := by
        apply Nat.mul_le_mul hBudget
        exact Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (by omega)
      _ = _ := by rw [Nat.pow_add, ← Nat.mul_assoc, terminalBudget]
    have hHigh : 600 ≤ hi := by
      by_contra! h
      have hUpper := Nat.mul_le_mul_left terminalBudget
        (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (show hi ≤ 600 by omega))
      have hTooSmall : terminalBudget * 11 ^ 600 < 10 ^ 1598 := by decide +kernel
      exact hAB.2.not_ge ((hX.trans_le hUpper).trans hTooSmall).le
    let d := r * t
    have hDSize : d * A < 2 * terminalBudget := by
      apply Nat.lt_of_mul_lt_mul_right (a := w)
      calc
        (d * A) * w = X := by
          change (d * A) * w = A * B
          rw [hBW]
          dsimp only [d]
          ac_rfl
        _ < terminalBudget * (w + 1) :=
          hX.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos _) hHighDvd))
        _ ≤ (2 * terminalBudget) * w := by
          rw [Nat.mul_comm 2 terminalBudget, Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (by omega)
    have hd : d < 10 ^ 170 := by
      by_contra! h
      have hLarge := Nat.mul_le_mul h hAB.1.le
      exact (by decide +kernel : 2 * terminalBudget ≤ (10 : ℕ) ^ 170 * 10 ^ 799).not_gt
        (hLarge.trans_lt hDSize)
    have hDiv : 11 ^ 600 ∣ B + d := by
      have hForm : B + d = (w + 1) * d := by
        rw [hBW, Nat.add_mul, Nat.one_mul]
        dsimp only [d]
        ac_rfl
      rw [hForm]
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 11 hHigh) hHighDvd) _
    have hMod := Nat.mod_eq_zero_of_dvd hDiv
    have hdMod : d < 11 ^ 600 := hd.trans (by decide +kernel)
    have hSum : B % 11 ^ 600 + d < 11 ^ 600 :=
      (Nat.add_le_add_left hd.le _).trans_lt hResidue.2.2
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdMod, Nat.mod_eq_of_lt hSum] at hMod
    omega
  rcases one_weight_le_44 hB hq hu ht hqDvd huDvd hResidue.1 with hLow | hLow
  · exact hReject q u aq au hu hB rfl hLow huDvd
  · exact hReject u q au aq hq (hB.trans (by rw [Nat.mul_comm q u]))
      (Nat.add_comm aq au) hLow hqDvd

#print axioms sophie_split_contradiction

end OMA.Erdos1052Z11SophieSourceBudget
