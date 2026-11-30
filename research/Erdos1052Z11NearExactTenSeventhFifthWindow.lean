import Erdos1052Z11NearFifthCandidateCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeventhThresholds

open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList)
open OMA.Erdos1052Z11NearFifthSourceCandidates (nearFifthSourceCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open private sourceCandidateAt from Erdos1052Z11NearFifthSourceCandidates

private def fifthSourceWindow (d lo hi : ℕ) : List ℕ :=
  (List.range 8).flatMap fun j =>
    let base := 11 ^ j * d
    let low := ((lo + 1) / base).log2
    let high := min 25 ((hi + 1) / base).log2
    (List.range (high - low)).filterMap fun i => sourceCandidateAt d (i + low + 1) j

private theorem fifth_source_mem_window {d x lo hi : ℕ}
    (hx : x ∈ nearFifthSourceCandidates d) (hLo : lo < x) (hHi : x ≤ hi) :
    x ∈ fifthSourceWindow d lo hi := by
  unfold nearFifthSourceCandidates at hx
  obtain ⟨i,hiRange,hAtJ⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
  obtain ⟨j,hjRange,hAt⟩ := List.mem_filterMap.mp hAtJ
  have hForm : 2 ^ (i + 1) * 11 ^ j * d - 1 = x := by
    unfold sourceCandidateAt at hAt
    dsimp only at hAt
    split at hAt
    · exact Option.some.inj hAt
    · contradiction
  have hPos : 0 < 2 ^ (i + 1) * 11 ^ j * d := by omega
  let base := 11 ^ j * d
  let low := ((lo + 1) / base).log2
  let high := min 25 ((hi + 1) / base).log2
  have hEq : 2 ^ (i + 1) * base = x + 1 := by
    rw [← Nat.mul_assoc]
    omega
  have hBase : 0 < base := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hEq
    omega
  have hTooSmall : ¬ (2 : ℕ) ^ (i + 1) ≤ (lo + 1) / base := by
    intro h
    have hMul := (Nat.le_div_iff_mul_le hBase).mp h
    rw [hEq] at hMul
    omega
  have hLow : low < i + 1 := by
    change ((lo + 1) / base).log2 < i + 1
    by_cases hZero : (lo + 1) / base = 0
    · simp only [hZero,Nat.log2_zero]
      exact Nat.succ_pos i
    · exact lt_of_not_ge (fun h => hTooSmall ((Nat.le_log2 hZero).mp h))
  have hDiv : (2 : ℕ) ^ (i + 1) ≤ (hi + 1) / base :=
    (Nat.le_div_iff_mul_le hBase).mpr (hEq.le.trans (Nat.add_le_add_right hHi 1))
  have hPositive : 0 < (hi + 1) / base := (by positivity : 0 < (2 : ℕ) ^ (i + 1)).trans_le hDiv
  have hiMax := Nat.succ_le_of_lt (List.mem_range.mp hiRange)
  have hHigh : i + 1 ≤ high := le_min hiMax ((Nat.le_log2 hPositive.ne').mpr hDiv)
  have hIndexIn : i - low < high - low := by omega
  unfold fifthSourceWindow
  apply List.mem_flatMap.mpr
  refine ⟨j,hjRange, List.mem_filterMap.mpr ⟨i - low, List.mem_range.mpr hIndexIn, ?_⟩⟩
  have hIndex : i - low + low + 1 = i + 1 := by omega
  change sourceCandidateAt d (i - low + low + 1) j = some x
  rw [hIndex]
  exact hAt

/-- The fifth candidates that can enter the critical interval. -/
def fifthCandidatesInWindow (b c p q r s lo hi : ℕ) : List ℕ :=
  ((nearEightCoreList b c 4 ++ nearFifthHighCoreList b c).filter
      fun x => decide (lo < x ∧ x ≤ hi)) ++
    [p,q,r,s].flatMap fun d => fifthSourceWindow d lo hi

theorem fifth_mem_window {b c p q r s x lo hi : ℕ} (hx : x ∈ nearFifthCandidates b c p q r s)
    (hLo : lo < x) (hHi : x ≤ hi) : x ∈ fifthCandidatesInWindow b c p q r s lo hi := by
  unfold nearFifthCandidates at hx
  have hRaw := (Finset.mem_filter.mp hx).1
  unfold fifthCandidatesInWindow
  apply List.mem_append.mpr
  rcases Finset.mem_union.mp hRaw with hCore | hSource
  · apply Or.inl
    apply List.mem_filter.mpr
    refine ⟨List.mem_append.mpr ?_, decide_eq_true ⟨hLo,hHi⟩⟩
    rcases Finset.mem_union.mp hCore with hLow | hHigh
    · exact Or.inl (List.mem_toFinset.mp hLow)
    · exact Or.inr (List.mem_toFinset.mp hHigh)
  · apply Or.inr
    obtain ⟨d,hd,hSource⟩ := Finset.mem_biUnion.mp hSource
    have hdList : d ∈ [p,q,r,s] := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using hd
    exact List.mem_flatMap.mpr ⟨d,hdList,fifth_source_mem_window hSource hLo hHi⟩

end OMA.Erdos1052Z11NearExactTenSeventhThresholds
