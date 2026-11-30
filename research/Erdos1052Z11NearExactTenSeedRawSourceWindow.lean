import Erdos1052Z11NearExactTenSixthCandidateCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

open OMA.Erdos1052Z11NearFifthSourceCandidates (nearFifthSourceCandidates)
open OMA.Erdos1052Z11NearExactTenSixthSourceCandidates (nearExactTenSixthSourceCandidates)

private def gcdWindowCandidate (cap d a j : ℕ) : Option ℕ :=
  let x := 2 ^ a * 11 ^ j * d - 1
  if 41000000000000000000 < x ∧ x < cap ∧
    x.gcd (32589158477190044730 * 70746471270782959) = 1 then some x else none

/-- Keep all in-range sources whose successor has the required shape and whose small-prime
test passes. The selected intervals can be checked without repeating modular exponentiation. -/
def rawGcdSourceWindow (aMax jCount cap d lo hi : ℕ) : List ℕ :=
  (List.range jCount).flatMap fun j =>
    let base := 11 ^ j * d
    let low := ((lo + 1) / base).log2
    let high := min aMax ((hi + 1) / base).log2
    (List.range (high - low)).filterMap fun i => gcdWindowCandidate cap d (i + low + 1) j

private theorem mem_raw_gcd_source_window {aMax jCount cap d i j x lo hi : ℕ}
    (hiRange : i ∈ List.range aMax) (hjRange : j ∈ List.range jCount)
    (hAt : gcdWindowCandidate cap d (i + 1) j = some x)
    (hForm : 2 ^ (i + 1) * 11 ^ j * d - 1 = x)
    (hLo : lo < x) (hHi : x ≤ hi) : x ∈ rawGcdSourceWindow aMax jCount cap d lo hi := by
  have hPos : 0 < 2 ^ (i + 1) * 11 ^ j * d := by omega
  let base := 11 ^ j * d
  let low := ((lo + 1) / base).log2
  let high := min aMax ((hi + 1) / base).log2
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
  unfold rawGcdSourceWindow
  apply List.mem_flatMap.mpr
  refine ⟨j,hjRange, List.mem_filterMap.mpr ⟨i - low, List.mem_range.mpr hIndexIn, ?_⟩⟩
  have hIndex : i - low + low + 1 = i + 1 := by omega
  change gcdWindowCandidate cap d (i - low + low + 1) j = some x
  rw [hIndex]
  exact hAt

section Fifth
open private sourceCandidateAt from Erdos1052Z11NearFifthSourceCandidates

theorem fifth_source_mem_raw_window {d x lo hi : ℕ}
    (hx : x ∈ nearFifthSourceCandidates d) (hLo : lo < x) (hHi : x ≤ hi) :
    x ∈ rawGcdSourceWindow 25 8 (22 * 10 ^ 26) d lo hi := by
  unfold nearFifthSourceCandidates at hx
  obtain ⟨i,hiRange,hAtJ⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
  obtain ⟨j,hjRange,hAt⟩ := List.mem_filterMap.mp hAtJ
  unfold sourceCandidateAt at hAt
  dsimp only at hAt
  split at hAt
  · rename_i hTest
    have hForm := Option.some.inj hAt
    have hWeak : gcdWindowCandidate (22 * 10 ^ 26) d (i + 1) j = some x := by
      unfold gcdWindowCandidate
      dsimp only
      rw [if_pos ⟨hTest.1,hTest.2.1,hTest.2.2.1⟩,hForm]
    exact mem_raw_gcd_source_window hiRange hjRange hWeak hForm hLo hHi
  · contradiction

end Fifth

section Sixth
open private sourceCandidateAt from Erdos1052Z11NearExactTenSixthSourceCandidates

theorem sixth_source_mem_raw_window {d x lo hi : ℕ}
    (hx : x ∈ nearExactTenSixthSourceCandidates d) (hLo : lo < x) (hHi : x ≤ hi) :
    x ∈ rawGcdSourceWindow 29 9 (41 * 10 ^ 27) d lo hi := by
  unfold nearExactTenSixthSourceCandidates at hx
  obtain ⟨i,hiRange,hAtJ⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
  obtain ⟨j,hjRange,hAt⟩ := List.mem_filterMap.mp hAtJ
  unfold sourceCandidateAt at hAt
  dsimp only at hAt
  split at hAt
  · rename_i hTest
    have hForm := Option.some.inj hAt
    have hWeak : gcdWindowCandidate (41 * 10 ^ 27) d (i + 1) j = some x := by
      unfold gcdWindowCandidate
      dsimp only
      rw [if_pos ⟨hTest.1,hTest.2.1,hTest.2.2.1⟩,hForm]
    exact mem_raw_gcd_source_window hiRange hjRange hWeak hForm hLo hHi
  · contradiction

end Sixth

#print axioms fifth_source_mem_raw_window
#print axioms sixth_source_mem_raw_window

end OMA.Erdos1052Z11NearExactTenSeedTraversal
