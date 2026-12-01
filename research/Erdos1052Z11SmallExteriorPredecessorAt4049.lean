import Erdos1052Z11ExteriorSuccessorOddSupport
import Erdos1052Z11FarNineCatalogData

namespace OMA.Erdos1052Z11SmallExteriorPredecessorAt4049

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

set_option exponentiation.threshold 8000

/-- Below the exterior cap, a predecessor link has multiplier two or eight.
The shared residue class modulo three removes the even power of two. -/
theorem small_exterior_predecessor_or_core_shape {T : Finset ℕ} {p a q : ℕ}
    (hFloor : ∀ d ∈ T, 25364273089539473407 ≤ d ∧ d % 3 = 1)
    (hp : p ∈ T) (hpCap : p ≤ 241167077249648952964) (ha : 1 ≤ a)
    (hEq : p + 1 = 2 ^ a * q)
    (hShape : (∃ j A : ℕ, j ≤ 22 ∧ A ∈ farTwoFreeMultiplierList ∧ q = 11 ^ j * A) ∨
      (∃ j d : ℕ, j ≤ 3 ∧ d ∈ T ∧ d < p ∧ q = 11 ^ j * d)) :
    (∃ a j A : ℕ, 1 ≤ a ∧ a ≤ 67 ∧ j ≤ 19 ∧ A ∈ farTwoFreeMultiplierList ∧
      p = 2 ^ a * 11 ^ j * A - 1) ∨
    ∃ d ∈ T, d < p ∧ (p + 1 = 2 * d ∨ p + 1 = 8 * d) := by
  rcases hShape with ⟨j, A, _, hA, hq⟩ | ⟨j, d, _, hd, hdp, hq⟩
  · left
    rw [hq, ← Nat.mul_assoc] at hEq
    have hAPos : 0 < A := by
      by_contra! hZero
      simp [show A = 0 by omega] at hEq
    have hTwoPos : 0 < (2 : ℕ) ^ a := Nat.pow_pos (by decide)
    have hElevenPos : 0 < (11 : ℕ) ^ j := Nat.pow_pos (by decide)
    have hTwo : (2 : ℕ) ^ a ≤ p + 1 := by
      rw [hEq, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hElevenPos hAPos)
    have hEleven : (11 : ℕ) ^ j ≤ p + 1 := by
      rw [hEq, Nat.mul_comm (2 ^ a) (11 ^ j), Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hTwoPos hAPos)
    have haCap : a ≤ 67 := by
      by_contra! haBig
      have hLower := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 68 ≤ a by omega)).trans hTwo
      exact (by decide +kernel : 241167077249648952964 + 1 < (2 : ℕ) ^ 68).not_ge
        (hLower.trans (Nat.succ_le_succ hpCap))
    have hjCap : j ≤ 19 := by
      by_contra! hjBig
      have hLower := (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ))
        (show 20 ≤ j by omega)).trans hEleven
      exact (by decide +kernel : 241167077249648952964 + 1 < (11 : ℕ) ^ 20).not_ge
        (hLower.trans (Nat.succ_le_succ hpCap))
    exact ⟨a, j, A, ha, haCap, hjCap, hA, by omega⟩
  · right
    rw [hq, ← Nat.mul_assoc] at hEq
    obtain ⟨hdLo, hdMod⟩ := hFloor d hd
    have hpMod := (hFloor p hp).2
    have hMult : (2 : ℕ) ^ a * 11 ^ j ≤ 9 := by
      by_contra! hBig
      have hLo := (Nat.mul_le_mul (show 10 ≤ (2 : ℕ) ^ a * 11 ^ j by omega) hdLo)
      have hCap : (10 : ℕ) * 25364273089539473407 ≤ p + 1 := hEq.symm ▸ hLo
      exact (by decide : 241167077249648952964 + 1 < 10 * 25364273089539473407).not_ge
        (hCap.trans (Nat.succ_le_succ hpCap))
    have hj : j = 0 := by
      by_contra hNe
      have hEleven := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (show 1 ≤ j by omega)
      have hLe := Nat.le_mul_of_pos_left ((11 : ℕ) ^ j) (show 0 < (2 : ℕ) ^ a by positivity)
      exact (by decide : ¬ (11 : ℕ) ^ 1 ≤ 9) (hEleven.trans (hLe.trans hMult))
    rw [hj, pow_zero, Nat.mul_one] at hEq hMult
    have haCap : a ≤ 3 := by
      by_contra! haBig
      have hLo := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 4 ≤ a by omega)
      exact (by decide : ¬ (2 : ℕ) ^ 4 ≤ 9) (hLo.trans hMult)
    refine ⟨d, hd, hdp, ?_⟩
    interval_cases a
    · exact Or.inl (by simpa only [pow_one] using hEq)
    · norm_num at hEq
      omega
    · exact Or.inr (by simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using hEq)

#print axioms small_exterior_predecessor_or_core_shape

end OMA.Erdos1052Z11SmallExteriorPredecessorAt4049
