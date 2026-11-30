import Erdos1052Z11NearFourthThresholdArithmetic

namespace OMA.Erdos1052Z11NearFifthThresholds

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearFourthThresholds (criticalGap criticalLower)

def doubleCritical (S : ℕ × ℕ) (k : ℕ) : ℕ :=
  2 * ((k + 2) * S.1) / criticalGap S k

theorem scaled_lt_of_threshold_le {S : ℕ × ℕ} {k : ℕ}
    (hGap : S.1 < 2 * S.2) (hHi : lowerThreshold S ≤ k) :
    (k + 2) * S.1 < 2 * (k + 1) * S.2 := by
  have hN : S.1 < (k + 1) * (2 * S.2 - S.1) :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hGap)).mp (Nat.lt_succ_of_le hHi)
  have hSum : (k + 1) * (2 * S.2 - S.1) + (k + 1) * S.1 = 2 * (k + 1) * S.2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hGap.le]
    ring
  have hNumerator : (k + 2) * S.1 = (k + 1) * S.1 + S.1 := by ring
  omega

theorem critical_lower_le_of_double {S : ℕ × ℕ} {r k : ℕ}
    (hScale : (k + 2) * S.1 < 2 * (k + 1) * S.2)
    (hr : doubleCritical S k < r) :
    criticalLower (extendProducts S r) k ≤ r := by
  let N := (k + 2) * S.1
  let G := criticalGap S k
  let T := extendProducts S r
  have hCross : 2 * N < r * G :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hScale)).mp hr
  have hGap : criticalGap T k = r * G - N := by
    have hNum : (k + 2) * T.1 = N * r + N := by
      change (k + 2) * (S.1 * (r + 1)) = ((k + 2) * S.1) * r + (k + 2) * S.1
      ring
    have hProd : 2 * (k + 1) * T.2 = (2 * (k + 1) * S.2) * r := by
      change 2 * (k + 1) * (S.2 * r) = (2 * (k + 1) * S.2) * r
      ring
    unfold criticalGap
    rw [hProd, hNum, mul_comm r G]
    unfold G criticalGap N
    rw [Nat.sub_mul, Nat.sub_sub]
  have hPos : 0 < criticalGap T k := by
    rw [hGap]
    omega
  have hLt : N < criticalGap T k := by rw [hGap]; omega
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hPos).mpr
  change (k + 2) * (S.1 * (r + 1)) < (r + 1) * criticalGap T k
  calc
    (k + 2) * (S.1 * (r + 1)) = (r + 1) * N := by dsimp [N]; ring
    _ < (r + 1) * criticalGap T k := Nat.mul_lt_mul_of_pos_left hLt (Nat.succ_pos r)

end OMA.Erdos1052Z11NearFifthThresholds
