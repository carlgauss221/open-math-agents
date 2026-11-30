import Erdos1052Z11NearExactTenSeedWindowRound
import Erdos1052Z11NearExactTenPrefixCuts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeedCuts

open OMA.Erdos1052Z11NearExactTenSeedWindowBalance
  (seedWindowNum seedWindowDen seedWindowUpper seed_window_upper_lt_of_threshold)
open OMA.Erdos1052Z11NearExactTenSeedWindowRound
  (roundedSeedWindowUpper seed_window_upper_le_rounded)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open private pow_linear from Erdos1052Z11TenPrefixRanges

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Given two large seed factors, count only the remaining moderate primes. -/
def seededRemainingCutoff (k : ℕ) (R : ℕ × ℕ) : ℕ :=
  k * (roundedSeedWindowUpper (lowerThreshold R) + 2)

theorem minimum_lt_seeded_remaining_cutoff {x k : ℕ} {R : ℕ × ℕ}
    (hx : 0 < x) (hk : 0 < k) (hRaw : R.1 < 2 * R.2)
    (hT : lowerThreshold R ≤ 17 * 10 ^ 28)
    (hWeight : seedWindowDen R.2 * x ^ k ≤ seedWindowNum R.1 * (x + 1) ^ k) :
    x < seededRemainingCutoff k R := by
  let A := seedWindowNum R.1
  let N := seedWindowDen R.2
  let G := N - A
  have hAN : A < N := (seed_window_upper_lt_of_threshold hRaw hT).1
  have hG : 0 < G := Nat.sub_pos_of_lt hAN
  have hLin : x * G ≤ k * N := by
    by_cases hSmall : x ≤ k
    · exact (Nat.mul_le_mul_left x (Nat.sub_le N A)).trans (Nat.mul_le_mul_right N hSmall)
    · have hBig := (lt_of_not_ge hSmall).le
      have hMul : ((x - k) * N) * x ^ k ≤ (x * A) * x ^ k := calc
        _ = (x - k) * (N * x ^ k) := by rw [Nat.mul_assoc]
        _ ≤ (x - k) * (A * (x + 1) ^ k) := Nat.mul_le_mul_left _ hWeight
        _ = A * ((x - k) * (x + 1) ^ k) := by ac_rfl
        _ ≤ A * x ^ (k + 1) := Nat.mul_le_mul_left A (pow_linear x k hBig)
        _ = _ := by rw [pow_succ]; ac_rfl
      have hCancel := Nat.le_of_mul_le_mul_right hMul (pow_pos hx _)
      have hSplit : x * N = (x - k) * N + k * N := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hBig]
      have hSplit' : x * N = x * G + x * A := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hAN.le]
      omega
  have hCap := seed_window_upper_le_rounded hRaw hT
  have hA : A < (seedWindowUpper R + 1) * G :=
    (Nat.div_lt_iff_lt_mul hG).mp (Nat.lt_succ_self (seedWindowUpper R))
  have hN : N < (roundedSeedWindowUpper (lowerThreshold R) + 2) * G := by
    calc
      N = A + G := (Nat.add_sub_of_le hAN.le).symm
      _ < (seedWindowUpper R + 1) * G + G := Nat.add_lt_add_right hA _
      _ = (seedWindowUpper R + 2) * G := by ring
      _ ≤ (roundedSeedWindowUpper (lowerThreshold R) + 2) * G :=
        Nat.mul_le_mul_right G (Nat.add_le_add_right hCap 2)
  have hMul : x * G < seededRemainingCutoff k R * G := by
    rw [seededRemainingCutoff, Nat.mul_assoc]
    exact hLin.trans_lt (Nat.mul_lt_mul_of_pos_left hN hk)
  exact Nat.lt_of_mul_lt_mul_right hMul

/-- The raw abundance gap and its threshold persist when removing the last prime. -/
theorem threshold_le_of_extend {R : ℕ × ℕ} {x : ℕ}
    (hRaw : (extendProducts R x).1 < 2 * (extendProducts R x).2) :
    R.1 < 2 * R.2 ∧ lowerThreshold R ≤ lowerThreshold (extendProducts R x) := by
  change R.1 * (x + 1) < 2 * (R.2 * x) at hRaw
  rw [← Nat.mul_assoc] at hRaw
  have hOld : R.1 < 2 * R.2 := by
    by_contra! hNo
    exact (not_le_of_gt hRaw)
      ((Nat.mul_le_mul_right x hNo).trans (Nat.mul_le_mul_left R.1 x.le_succ))
  refine ⟨hOld, ?_⟩
  unfold lowerThreshold
  change R.1 / (2 * R.2 - R.1) ≤
    (R.1 * (x + 1)) / (2 * (R.2 * x) - R.1 * (x + 1))
  rw [← Nat.mul_assoc]
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hRaw)).mpr
  have hGap : (2 * R.2) * x - R.1 * (x + 1) ≤ (2 * R.2 - R.1) * (x + 1) := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ x.le_succ) _
  exact (Nat.mul_le_mul_left _ hGap).trans
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))

end OMA.Erdos1052Z11NearExactTenSeedCuts
