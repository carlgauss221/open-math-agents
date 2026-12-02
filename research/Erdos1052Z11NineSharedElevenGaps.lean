import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NineSharedElevenGaps

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4000

private def idleGapAt (e : ℕ) : Bool :=
  decide (244 * 121 * 2 ^ 429 < (11 : ℕ) ^ e % 2 ^ 452) &&
    decide ((11 : ℕ) ^ e % 2 ^ 2292 + (244 * 121 * 2 ^ 429) * 2 ^ 451 * 11 ^ 401 +
      122 * 2 ^ 226 + 1 < 2 ^ 2292)

private theorem idle_gaps_checked :
    (List.range 642).all (fun i => idleGapAt (798 + 4 * i)) = true := by
  decide +kernel

private theorem idle_gap_at_eq_true {e : ℕ}
    (heLo : 798 ≤ e) (heHi : e ≤ 3362) (he4 : e % 4 = 2) :
    idleGapAt e = true := by
  let i := (e - 798) / 4
  have hi : i < 642 := by
    dsimp only [i]
    omega
  have he : 798 + 4 * i = e := by
    dsimp only [i]
    omega
  have h := List.all_eq_true.mp idle_gaps_checked i (List.mem_range.mpr hi)
  rwa [he] at h

/-- The residue modulo `2^452` exceeds the correction for two large leaf weights. -/
theorem nine_shared_eleven_gap_452 {e : ℕ}
    (heLo : 798 ≤ e) (heHi : e ≤ 3362) (he4 : e % 4 = 2) :
    244 * 121 * 2 ^ 429 < (11 : ℕ) ^ e % 2 ^ 452 := by
  have h := idle_gap_at_eq_true heLo heHi he4
  rw [idleGapAt, Bool.and_eq_true_iff] at h
  exact of_decide_eq_true h.1

/-- The residue modulo `2^2292` leaves room for the small leaf correction. -/
theorem nine_shared_eleven_gap_2292 {e : ℕ}
    (heLo : 798 ≤ e) (heHi : e ≤ 3362) (he4 : e % 4 = 2) :
    (11 : ℕ) ^ e % 2 ^ 2292 + (244 * 121 * 2 ^ 429) * 2 ^ 451 * 11 ^ 401 +
      122 * 2 ^ 226 + 1 < 2 ^ 2292 := by
  have h := idle_gap_at_eq_true heLo heHi he4
  rw [idleGapAt, Bool.and_eq_true_iff] at h
  exact of_decide_eq_true h.2

#print axioms nine_shared_eleven_gap_452
#print axioms nine_shared_eleven_gap_2292

end OMA.Erdos1052Z11NineSharedElevenGaps
