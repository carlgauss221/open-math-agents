import Erdos1052Z11NearFifthThresholdArithmetic

namespace OMA.Erdos1052Z11NearExactTenSeventhThresholds

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearFourthThresholds (criticalGap)

def seventhMaximum : ℕ := 17 * 10 ^ 28

def scaledCritical (S : ℕ × ℕ) (k factor : ℕ) : ℕ :=
  factor * ((k + 2) * S.1) / criticalGap S k

/-- Each sufficiently large insertion reduces the required factor of the next cutoff by one. -/
theorem scaled_critical_le_after_insert {S : ℕ × ℕ} {r k factor : ℕ}
    (hScale : (k + 2) * S.1 < 2 * (k + 1) * S.2)
    (hr : scaledCritical S k (factor + 1) < r) :
    scaledCritical (extendProducts S r) k factor ≤ r := by
  let N := (k + 2) * S.1
  let G := criticalGap S k
  let T := extendProducts S r
  have hCross : (factor + 1) * N < r * G :=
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
  have hAdd : (factor + 1) * N = factor * N + N := by ring
  rw [hAdd] at hCross
  have hLt : factor * N < criticalGap T k := by rw [hGap]; omega
  have hPos := (Nat.zero_le (factor * N)).trans_lt hLt
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hPos).mpr
  change factor * ((k + 2) * (S.1 * (r + 1))) < (r + 1) * criticalGap T k
  calc
    factor * ((k + 2) * (S.1 * (r + 1))) = (r + 1) * (factor * N) := by dsimp [N]; ring
    _ < (r + 1) * criticalGap T k := Nat.mul_lt_mul_of_pos_left hLt (Nat.succ_pos r)

end OMA.Erdos1052Z11NearExactTenSeventhThresholds
