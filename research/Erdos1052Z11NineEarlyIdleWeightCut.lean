import Erdos1052Z11NineEarlyIdleElevenBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineEarlyIdleWeightCut

open private power_le_of_successor_and_dvd from Erdos1052Z11NineEarlyIdleElevenBounds

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1600

private theorem idle_weight_lt_of_cutoff {e E z k K D : ℕ}
    (hE : e ≤ E) (hK : 0 < K)
    (hCut : 2 * ((2 : ℕ) ^ 1401 / 11 ^ K) ^ (E / K - 1) < 11 ^ K)
    (hD : 0 < D) (hk : k ≤ e) (hZ : z + 1 = 2 * 11 ^ k * D)
    (hZSmall : z + 1 ≤ 2 ^ 1401) (hDiv : z ∣ 1 + 11 ^ e) :
    k < K := by
  by_contra! hKLarge
  let C := 2 * D
  have hC : 2 ≤ C := by dsimp only [C]; omega
  have hForm : C * 11 ^ k = z + 1 := by rw [hZ]; dsimp only [C]; ring
  have hPow : (11 : ℕ) ^ K ≤ 11 ^ k := Nat.pow_le_pow_right (by decide) hKLarge
  have hCMax : C ≤ (2 : ℕ) ^ 1401 / 11 ^ K := by
    refine (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr ?_
    exact (Nat.mul_le_mul_left C hPow).trans (hForm.trans_le hZSmall)
  have hCMaxPos : 0 < (2 : ℕ) ^ 1401 / 11 ^ K :=
    (by decide : 0 < 2).trans_le (hC.trans hCMax)
  have hQuotient : e / k ≤ E / K :=
    (Nat.div_le_div_right hE).trans (Nat.div_le_div_left hKLarge hK)
  have hUpper := power_le_of_successor_and_dvd
    (by decide : 1 < (11 : ℕ)) hC (hK.trans_le hKLarge) hk hForm hDiv
  apply hCut.not_ge
  calc
    11 ^ K ≤ 11 ^ k := hPow
    _ ≤ 2 * C ^ (e / k - 1) := hUpper
    _ ≤ 2 * ((2 : ℕ) ^ 1401 / 11 ^ K) ^ (E / K - 1) := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hCMax _).trans
        (Nat.pow_le_pow_right hCMaxPos (Nat.sub_le_sub_right hQuotient 1)))

/-- The idle factor has eleven weight at most 325 in the exponent window through 1954. -/
theorem nine_early_idle_weight_cut {e z k D : ℕ}
    (he : e ≤ 1954) (hD : 0 < D) (hk : k ≤ e)
    (hZ : z + 1 = 2 * 11 ^ k * D) (hZSmall : z + 1 ≤ 2 ^ 1401)
    (hDiv : z ∣ 1 + 11 ^ e) : k ≤ 325 :=
  Nat.le_of_lt_succ (idle_weight_lt_of_cutoff (K := 326) he (by decide) (by decide +kernel)
    hD hk hZ hZSmall hDiv)

/-- The sharper idle-weight limits cover the five exponents in the reduced catalogue. -/
theorem nine_early_idle_weight_cuts_for_catalog {e z k D : ℕ}
    (hD : 0 < D) (hk : k ≤ e)
    (hZ : z + 1 = 2 * 11 ^ k * D) (hZSmall : z + 1 ≤ 2 ^ 1401)
    (hDiv : z ∣ 1 + 11 ^ e) :
    (e ≤ 914 → k ≤ 270) ∧ (e ≤ 1138 → k ≤ 284) ∧ (e ≤ 1294 → k ≤ 303) :=
  ⟨fun he => Nat.le_of_lt_succ (idle_weight_lt_of_cutoff (K := 271) he (by decide)
      (by decide +kernel) hD hk hZ hZSmall hDiv),
    fun he => Nat.le_of_lt_succ (idle_weight_lt_of_cutoff (K := 285) he (by decide)
      (by decide +kernel) hD hk hZ hZSmall hDiv),
    fun he => Nat.le_of_lt_succ (idle_weight_lt_of_cutoff (K := 304) he (by decide)
      (by decide +kernel) hD hk hZ hZSmall hDiv)⟩

#print axioms nine_early_idle_weight_cut
#print axioms nine_early_idle_weight_cuts_for_catalog

end OMA.Erdos1052Z11NineEarlyIdleWeightCut
