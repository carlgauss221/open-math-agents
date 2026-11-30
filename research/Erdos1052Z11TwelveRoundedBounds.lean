import Erdos1052Z11TenPrefixRanges
import Erdos1052Z11TwelvePrefixArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveRoundedBounds

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts tenPrefixFeasible)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11TwelvePrefixArithmetic (twelvePrefixChecks)
open private seedNum seedDen from Erdos1052Z11FifthPrefixGapSieve
open private high_of_threshold from Erdos1052Z11SevenPrefixGapSieve
open private pow_linear from Erdos1052Z11TenPrefixRanges

/-- Common scale for the lower bound on the raw ratio and the upper bound on the seeded ratio. -/
def roundScale : ℕ := 10 ^ 65

/-- The entries enclose the two exact ratios after multiplication by the scale. -/
def RoundValid (R I : ℕ × ℕ) : Prop :=
  I.1 * R.2 ≤ roundScale * R.1 ∧ roundScale * seedNum * R.1 ≤ I.2 * seedDen * R.2

private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Round the raw ratio down and the seeded ratio up. -/
def initialRound (R : ℕ × ℕ) : ℕ × ℕ :=
  (roundScale * R.1 / R.2, ceilDiv (roundScale * seedNum * R.1) (seedDen * R.2))

/-- Append a weight and preserve the direction of both roundings. -/
def advanceRound (I : ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  (I.1 * (x + 1) / x, ceilDiv (I.2 * (x + 1)) x)

def roundLower (I : ℕ × ℕ) : ℕ :=
  I.1 / (2 * roundScale - I.1)

def roundUpper (I : ℕ × ℕ) (n cap : ℕ) : ℕ :=
  if I.2 < 2 * roundScale then
    n * (2 * roundScale) / (2 * roundScale - I.2)
  else cap

/-- The integer tail comparisons can use the rounded seeded ratio. -/
def roundedChecks (I : ℕ × ℕ) (y : ℕ) : Prop :=
  let L : ℕ := 52 * 10 ^ 28
  let K : ℕ := 5 * 10 ^ 59
  let k := max (y + 1) (roundLower I + 1)
  I.2 * (L + 1) ^ 3 < 2 * roundScale * L ^ 3 ∧
    I.2 * (k + 1) * (K + 1) ^ 2 < 2 * roundScale * k * K ^ 2

instance (I : ℕ × ℕ) (y : ℕ) : Decidable (roundedChecks I y) := by
  unfold roundedChecks
  infer_instance

private theorem roundScale_pos : 0 < roundScale := by
  unfold roundScale
  positivity

private theorem seedDen_pos : 0 < seedDen := by
  unfold seedDen
  positivity

private theorem le_ceilDiv_mul (a : ℕ) {b : ℕ} (hb : 0 < b) :
    a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have h := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self ((a + b - 1) / b))
  change a + b - 1 < ((a + b - 1) / b + 1) * b at h
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem initial_round_valid {R : ℕ × ℕ} (hB : 0 < R.2) :
    RoundValid R (initialRound R) := by
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  simpa only [initialRound, Nat.mul_assoc] using
    le_ceilDiv_mul (roundScale * seedNum * R.1) (Nat.mul_pos seedDen_pos hB)

theorem advance_round_valid {R I : ℕ × ℕ} {x : ℕ}
    (hI : RoundValid R I) (hx : 0 < x) :
    RoundValid (extendProducts R x) (advanceRound I x) := by
  rcases hI with ⟨hLo, hHi⟩
  constructor
  · change (I.1 * (x + 1) / x) * (R.2 * x) ≤ roundScale * (R.1 * (x + 1))
    calc
      _ = (I.1 * (x + 1) / x * x) * R.2 := by ac_rfl
      _ ≤ (I.1 * (x + 1)) * R.2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = (I.1 * R.2) * (x + 1) := by ac_rfl
      _ ≤ (roundScale * R.1) * (x + 1) := Nat.mul_le_mul_right _ hLo
      _ = _ := by ac_rfl
  · change roundScale * seedNum * (R.1 * (x + 1)) ≤
      ceilDiv (I.2 * (x + 1)) x * seedDen * (R.2 * x)
    calc
      _ = (roundScale * seedNum * R.1) * (x + 1) := by ac_rfl
      _ ≤ (I.2 * seedDen * R.2) * (x + 1) := Nat.mul_le_mul_right _ hHi
      _ = (I.2 * (x + 1)) * (seedDen * R.2) := by ac_rfl
      _ ≤ (ceilDiv (I.2 * (x + 1)) x * x) * (seedDen * R.2) :=
        Nat.mul_le_mul_right _ (le_ceilDiv_mul _ hx)
      _ = _ := by ac_rfl

private theorem low_lt_twice_scale {R I : ℕ × ℕ} (hI : RoundValid R I)
    (hB : 0 < R.2) (hR : R.1 < 2 * R.2) : I.1 < 2 * roundScale := by
  apply (Nat.mul_lt_mul_left hB).mp
  calc
    R.2 * I.1 = I.1 * R.2 := Nat.mul_comm _ _
    _ ≤ roundScale * R.1 := hI.1
    _ < roundScale * (2 * R.2) := Nat.mul_lt_mul_of_pos_left hR roundScale_pos
    _ = R.2 * (2 * roundScale) := by ac_rfl

private theorem raw_ge_of_le_round_lower {R I : ℕ × ℕ} {x : ℕ}
    (hI : RoundValid R I) (hLo : I.1 < 2 * roundScale) (hx : x ≤ roundLower I) :
    2 * (R.2 * x) ≤ R.1 * (x + 1) := by
  have hHigh : 2 * (roundScale * x) ≤ I.1 * (x + 1) := high_of_threshold hLo hx
  refine Nat.le_of_mul_le_mul_left ?_ roundScale_pos
  calc
    roundScale * (2 * (R.2 * x)) = R.2 * (2 * (roundScale * x)) := by ac_rfl
    _ ≤ R.2 * (I.1 * (x + 1)) := Nat.mul_le_mul_left _ hHigh
    _ = (I.1 * R.2) * (x + 1) := by ac_rfl
    _ ≤ (roundScale * R.1) * (x + 1) := Nat.mul_le_mul_right _ hI.1
    _ = _ := by ac_rfl

theorem round_lower_lt {R I : ℕ × ℕ} {x k : ℕ}
    (hI : RoundValid R I) (hB : 0 < R.2) (hx : 0 < x)
    (hF : tenPrefixFeasible (extendProducts R x) x k) : roundLower I < x := by
  have hRaw : R.1 * (x + 1) < 2 * (R.2 * x) := hF.1
  have hR : R.1 < 2 * R.2 := by
    apply (Nat.mul_lt_mul_left hx).mp
    calc
      x * R.1 ≤ (x + 1) * R.1 := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = R.1 * (x + 1) := Nat.mul_comm _ _
      _ < 2 * (R.2 * x) := hRaw
      _ = x * (2 * R.2) := by ac_rfl
  exact lt_of_not_ge fun hx' =>
    (not_le_of_gt hRaw) (raw_ge_of_le_round_lower hI (low_lt_twice_scale hI hB hR) hx')

private theorem round_lower_le_threshold {R I : ℕ × ℕ}
    (hI : RoundValid R I) (hB : 0 < R.2) (hR : R.1 < 2 * R.2) :
    roundLower I ≤ lowerThreshold R := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hR)).mpr
  have hRaw := raw_ge_of_le_round_lower hI (low_lt_twice_scale hI hB hR)
    (le_refl (roundLower I))
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hRaw
  have hSplit : roundLower I * (2 * R.2 - R.1) + R.1 * roundLower I =
      (2 * R.2) * roundLower I := by
    rw [Nat.mul_comm (roundLower I), ← Nat.add_mul, Nat.sub_add_cancel hR.le]
  omega

private theorem pow_reachable_of_exact {R I : ℕ × ℕ} {x k : ℕ}
    (hI : RoundValid R I) (hB : 0 < R.2)
    (hF : tenPrefixFeasible (extendProducts R x) x k) :
    (2 * roundScale) * x ^ (k + 1) ≤ I.2 * (x + 1) ^ (k + 1) := by
  have hExact : (2 * seedDen * R.2) * x ^ (k + 1) ≤
      (seedNum * R.1) * (x + 1) ^ (k + 1) := by
    have h := hF.2
    change (2 * seedDen * (R.2 * x)) * x ^ k ≤
      (seedNum * (R.1 * (x + 1))) * (x + 1) ^ k at h
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos seedDen_pos hB)
  calc
    (2 * roundScale) * x ^ (k + 1) * (seedDen * R.2) =
      roundScale * ((2 * seedDen * R.2) * x ^ (k + 1)) := by ac_rfl
    _ ≤ roundScale * ((seedNum * R.1) * (x + 1) ^ (k + 1)) :=
      Nat.mul_le_mul_left _ hExact
    _ = (roundScale * seedNum * R.1) * (x + 1) ^ (k + 1) := by ac_rfl
    _ ≤ (I.2 * seedDen * R.2) * (x + 1) ^ (k + 1) :=
      Nat.mul_le_mul_right _ hI.2
    _ = _ := by ac_rfl

theorem le_round_upper {R I : ℕ × ℕ} {x k cap : ℕ}
    (hI : RoundValid R I) (hB : 0 < R.2) (hx : 0 < x) (hxCap : x ≤ cap)
    (hF : tenPrefixFeasible (extendProducts R x) x k) :
    x ≤ roundUpper I (k + 1) cap := by
  unfold roundUpper
  split
  · rename_i hDiff
    let C := 2 * roundScale
    let N := I.2
    change N < C at hDiff
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hDiff)).mpr
    change x * (C - N) ≤ (k + 1) * C
    by_cases hSmall : x ≤ k + 1
    · exact (Nat.mul_le_mul_left x (Nat.sub_le C N)).trans (Nat.mul_le_mul_right C hSmall)
    · have hBig : k + 1 ≤ x := (lt_of_not_ge hSmall).le
      have hWeight : C * x ^ (k + 1) ≤ N * (x + 1) ^ (k + 1) :=
        pow_reachable_of_exact hI hB hF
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

private theorem lt_of_scaled_cap {A B H N D : ℕ} (hB : 0 < B)
    (hScale : roundScale * A ≤ H * B) (hCap : H * N < 2 * roundScale * D) :
    A * N < 2 * B * D := by
  apply Nat.lt_of_mul_lt_mul_left (a := roundScale)
  calc
    roundScale * (A * N) = (roundScale * A) * N := by ac_rfl
    _ ≤ (H * B) * N := Nat.mul_le_mul_right _ hScale
    _ = B * (H * N) := by ac_rfl
    _ < B * (2 * roundScale * D) := Nat.mul_lt_mul_of_pos_left hCap hB
    _ = _ := by ac_rfl

private theorem successor_cap_mono {A B k t : ℕ} (hk : 0 < k) (hkt : k ≤ t)
    (h : A * (k + 1) < B * k) : A * (t + 1) < B * t := by
  have hRatio : (t + 1) * k ≤ (k + 1) * t := by
    simp only [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm t k]
    exact Nat.add_le_add_left hkt _
  apply Nat.lt_of_mul_lt_mul_right (a := k)
  calc
    (A * (t + 1)) * k = A * ((t + 1) * k) := by ac_rfl
    _ ≤ A * ((k + 1) * t) := Nat.mul_le_mul_left _ hRatio
    _ = (A * (k + 1)) * t := by ac_rfl
    _ < (B * k) * t := Nat.mul_lt_mul_of_pos_right h (hk.trans_le hkt)
    _ = _ := by ac_rfl

theorem twelve_prefix_checks_of_rounded {R I : ℕ × ℕ} {y : ℕ}
    (hI : RoundValid R I) (hB : 0 < R.2) (hR : R.1 < 2 * R.2)
    (hChecks : roundedChecks I y) : twelvePrefixChecks R y := by
  let L : ℕ := 52 * 10 ^ 28
  let K : ℕ := 5 * 10 ^ 59
  let k := max (y + 1) (roundLower I + 1)
  let t := max (y + 1) (lowerThreshold R + 1)
  have hk : 0 < k := (Nat.succ_pos y).trans_le (le_max_left _ _)
  have hkt : k ≤ t := max_le_max le_rfl
    (Nat.succ_le_succ (round_lower_le_threshold hI hB hR))
  have hDen : 0 < seedDen * R.2 := Nat.mul_pos seedDen_pos hB
  have hScaled : roundScale * (seedNum * R.1) ≤ I.2 * (seedDen * R.2) := by
    simpa only [Nat.mul_assoc] using hI.2
  have hFirst : I.2 * (L + 1) ^ 3 < 2 * roundScale * L ^ 3 := hChecks.1
  have hSecond : I.2 * (k + 1) * (K + 1) ^ 2 < 2 * roundScale * k * K ^ 2 := hChecks.2
  have hSecond' : (I.2 * (K + 1) ^ 2) * (t + 1) < (2 * roundScale * K ^ 2) * t :=
    successor_cap_mono hk hkt
      (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hSecond)
  have hCap : I.2 * ((t + 1) * (K + 1) ^ 2) < 2 * roundScale * (t * K ^ 2) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hSecond'
  refine ⟨?_, ?_⟩
  · change seedNum * R.1 * (L + 1) ^ 3 < 2 * seedDen * R.2 * L ^ 3
    simpa only [Nat.mul_assoc] using lt_of_scaled_cap hDen hScaled hFirst
  · change seedNum * R.1 * (t + 1) * (K + 1) ^ 2 < 2 * seedDen * R.2 * t * K ^ 2
    simpa only [Nat.mul_assoc] using lt_of_scaled_cap hDen hScaled hCap

end OMA.Erdos1052Z11TwelveRoundedBounds
