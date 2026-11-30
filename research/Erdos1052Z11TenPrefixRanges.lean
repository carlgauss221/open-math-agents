import Erdos1052Z11TenPrefixProducts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TenPrefixRanges

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts tenPrefixFeasible)
open private seedNum seedDen from Erdos1052Z11FifthPrefixGapSieve

/-- The cutoff below which an added weight reaches at least two. -/
def lowerThreshold (R : ℕ × ℕ) : ℕ :=
  R.1 / (2 * R.2 - R.1)

/-- An integer bound for a weight that can still reach two. -/
def upperThreshold (R : ℕ × ℕ) (n cap : ℕ) : ℕ :=
  if seedNum * R.1 < 2 * seedDen * R.2 then
    n * (2 * seedDen * R.2) / (2 * seedDen * R.2 - seedNum * R.1)
  else cap

private theorem pow_linear (x n : ℕ) (hn : n ≤ x) :
    (x - n) * (x + 1) ^ n ≤ x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hStep : (x - (n + 1)) * (x + 1) ≤ x * (x - n) := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_sub_cancel_left, show n + 1 + t - n = t + 1 by omega]
      nlinarith
    calc
      (x - (n + 1)) * (x + 1) ^ (n + 1) =
          ((x - (n + 1)) * (x + 1)) * (x + 1) ^ n := by rw [pow_succ]; ac_rfl
      _ ≤ (x * (x - n)) * (x + 1) ^ n := Nat.mul_le_mul_right _ hStep
      _ = x * ((x - n) * (x + 1) ^ n) := by rw [Nat.mul_assoc]
      _ ≤ x * x ^ (n + 1) := Nat.mul_le_mul_left _ (ih (Nat.le_of_succ_le hn))
      _ = x ^ (n + 1 + 1) := by rw [pow_succ x (n + 1)]; ac_rfl

theorem lower_threshold_lt {R : ℕ × ℕ} {x k : ℕ} (hR : R.1 < 2 * R.2)
    (hF : tenPrefixFeasible (extendProducts R x) x k) : lowerThreshold R < x := by
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hR)).mpr
  have hRaw := hF.1
  change R.1 * (x + 1) < 2 * (R.2 * x) at hRaw
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hRaw
  have hSplit : x * (2 * R.2 - R.1) + R.1 * x = (2 * R.2) * x := by
    rw [Nat.mul_comm x, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hR)]
  omega

theorem le_upper_threshold {R : ℕ × ℕ} {x k cap : ℕ} (hx : 0 < x) (hxCap : x ≤ cap)
    (hF : tenPrefixFeasible (extendProducts R x) x k) : x ≤ upperThreshold R (k + 1) cap := by
  unfold upperThreshold
  split
  · rename_i hDiff
    let C := 2 * seedDen * R.2
    let N := seedNum * R.1
    change N < C at hDiff
    have hD : 0 < C - N := Nat.sub_pos_of_lt hDiff
    apply (Nat.le_div_iff_mul_le hD).mpr
    change x * (C - N) ≤ (k + 1) * C
    by_cases hSmall : x ≤ k + 1
    · exact (Nat.mul_le_mul_left x (Nat.sub_le C N)).trans (Nat.mul_le_mul_right C hSmall)
    · have hBig : k + 1 ≤ x := (lt_of_not_ge hSmall).le
      have hWeight : C * x ^ (k + 1) ≤ N * (x + 1) ^ (k + 1) := by
        have h := hF.2
        change (2 * seedDen * (R.2 * x)) * x ^ k ≤ (seedNum * (R.1 * (x + 1))) * (x + 1) ^ k at h
        simpa only [C, N, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
      have hMul : ((x - (k + 1)) * C) * x ^ (k + 1) ≤ (x * N) * x ^ (k + 1) := by
        calc
          ((x - (k + 1)) * C) * x ^ (k + 1) =
              (x - (k + 1)) * (C * x ^ (k + 1)) := by rw [Nat.mul_assoc]
          _ ≤ (x - (k + 1)) * (N * (x + 1) ^ (k + 1)) := Nat.mul_le_mul_left _ hWeight
          _ = N * ((x - (k + 1)) * (x + 1) ^ (k + 1)) := by ac_rfl
          _ ≤ N * x ^ (k + 1 + 1) := Nat.mul_le_mul_left _ (pow_linear x (k + 1) hBig)
          _ = (x * N) * x ^ (k + 1) := by rw [pow_succ]; ac_rfl
      have hCancel : (x - (k + 1)) * C ≤ x * N :=
        Nat.le_of_mul_le_mul_right hMul (pow_pos hx _)
      have hSplit : x * C = (x - (k + 1)) * C + (k + 1) * C := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hBig]
      have hSplit' : x * C = x * (C - N) + x * N := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hDiff.le]
      omega
  · exact hxCap

end OMA.Erdos1052Z11TenPrefixRanges
