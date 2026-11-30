import Erdos1052Z11NearSixCandidateData
import Erdos1052Z11TenPrefixRanges
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixPrefixChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourBounds (nearProducts belowSeededCut)
open OMA.Erdos1052Z11NearSixPrefixArithmetic
  (nearFeasible secondLimit thirdLimit fourthLimit fifthLimit)
open OMA.Erdos1052Z11NearSixCandidates
  (nearSixCoreList nearSixSourceList nearSixCoreCandidates nearSixSourcePairs)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private pow_linear from Erdos1052Z11TenPrefixRanges

set_option maxRecDepth 28000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

/-- A candidate can be supported by the enlarged core or by an earlier prime
actually present in the chosen prefix. -/
def nearSixEligible (b c : ℕ) (rank : Fin 4) (earlier : Finset ℕ) (x : ℕ) : Prop :=
  x ∈ nearSixCoreCandidates b c rank ∨
    ∃ d ∈ earlier, (d, x) ∈ nearSixSourcePairs b c rank

private def seededNumerator (R : ℕ × ℕ) : ℕ :=
  (2 ^ 414 + 1) * (11 ^ 78 + 1) * R.1

private def seededDenominator (R : ℕ × ℕ) : ℕ :=
  2 * 2 ^ 414 * 11 ^ 78 * R.2

private theorem lower_lt_of_feasible {R : ℕ × ℕ} {x k : ℕ} (hR : R.1 < 2 * R.2)
    (hx : nearFeasible R k x) : lowerThreshold R < x := by
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hR)).mpr
  have hRaw := hx.1
  change R.1 * (x + 1) < 2 * (R.2 * x) at hRaw
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hRaw
  have hSplit : x * (2 * R.2 - R.1) + R.1 * x = (2 * R.2) * x := by
    rw [Nat.mul_comm x, ← Nat.add_mul, Nat.sub_add_cancel hR.le]
  omega

private theorem linear_bound {C N x k : ℕ} (hx : 0 < x) (hDiff : N < C)
    (hWeight : C * x ^ k ≤ N * (x + 1) ^ k) : x ≤ k * C / (C - N) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hDiff)).mpr
  by_cases hSmall : x ≤ k
  · exact (Nat.mul_le_mul_left x (Nat.sub_le C N)).trans (Nat.mul_le_mul_right C hSmall)
  · have hBig : k ≤ x := (lt_of_not_ge hSmall).le
    have hMul : ((x - k) * C) * x ^ k ≤ (x * N) * x ^ k := by
      calc
        _ = (x - k) * (C * x ^ k) := by rw [Nat.mul_assoc]
        _ ≤ (x - k) * (N * (x + 1) ^ k) := Nat.mul_le_mul_left _ hWeight
        _ = N * ((x - k) * (x + 1) ^ k) := by ac_rfl
        _ ≤ N * x ^ (k + 1) := Nat.mul_le_mul_left _ (pow_linear x k hBig)
        _ = _ := by rw [pow_succ]; ac_rfl
    have hCancel : (x - k) * C ≤ x * N := Nat.le_of_mul_le_mul_right hMul (pow_pos hx _)
    have hSplit : x * C = (x - k) * C + k * C := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hBig]
    have hSplit' : x * C = x * (C - N) + x * N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hDiff.le]
    omega

private def linearUpper (R : ℕ × ℕ) (k : ℕ) : Option ℕ :=
  let N := seededNumerator R
  let C := seededDenominator R
  if N < C then some (k * C / (C - N)) else none

private def underUpper (x : ℕ) : Option ℕ → Bool
  | none => true
  | some hi => decide (x ≤ hi)

private theorem upper_ok_of_feasible {R : ℕ × ℕ} {k x : ℕ} (hx : 0 < x)
    (hFeasible : nearFeasible R k x) : underUpper x (linearUpper R k) = true := by
  have hWeight : seededDenominator R * x ^ k ≤ seededNumerator R * (x + 1) ^ k :=
    le_of_not_gt hFeasible.2
  unfold linearUpper
  dsimp only
  split
  · rename_i hDiff
    exact decide_eq_true (linear_bound hx hDiff hWeight)
  · rfl

private def cell (lo : ℕ) (hi : Option ℕ) (test : ℕ → Bool) (x : ℕ) : Bool :=
  if lo < x ∧ underUpper x hi = true then test x else true

private def scan (b c : ℕ) (rank : Fin 4) (earlier : Finset ℕ)
    (R : ℕ × ℕ) (k last : ℕ) (test : ℕ → Bool) : Bool :=
  let lo := max last (lowerThreshold R)
  let hi := linearUpper R k
  (nearSixCoreList b c rank).all (cell lo hi test) &&
    (nearSixSourceList b c rank).all
      (fun pair => if pair.1 ∈ earlier then cell lo hi test pair.2 else true)

private theorem scan_hit {b c k last x : ℕ} {rank : Fin 4} {earlier : Finset ℕ} {R : ℕ × ℕ}
    {test : ℕ → Bool} (hScan : scan b c rank earlier R k last test = true)
    (hRaw : R.1 < 2 * R.2) (hOrder : last < x)
    (hEligible : nearSixEligible b c rank earlier x) (hFeasible : nearFeasible R k x) :
    test x = true := by
  have hCell : cell (max last (lowerThreshold R)) (linearUpper R k) test x = true := by
    unfold scan at hScan
    obtain ⟨hCore, hPairs⟩ := Bool.and_eq_true_iff.mp hScan
    rcases hEligible with hCoreMem | ⟨d, hd, hPair⟩
    · exact List.all_eq_true.mp hCore x (List.mem_toFinset.mp hCoreMem)
    · have h := List.all_eq_true.mp hPairs (d, x) (List.mem_toFinset.mp hPair)
      simpa only [if_pos hd] using h
  have hLower := max_lt_iff.mpr ⟨hOrder, lower_lt_of_feasible hRaw hFeasible⟩
  have hUpper := upper_ok_of_feasible ((Nat.zero_le last).trans_lt hOrder) hFeasible
  have hBranch : max last (lowerThreshold R) < x ∧ underUpper x (linearUpper R k) = true :=
    ⟨hLower, hUpper⟩
  simpa only [cell, if_pos hBranch] using hCell

private def checkAfterR (b c p q r : ℕ) (R : ℕ × ℕ) : Bool :=
  decide (belowSeededCut R 2 fourthLimit) &&
    scan b c 3 {p, q, r} R 2 r (fun s => decide (belowSeededCut (extendProducts R s) 1 fifthLimit))

private def checkAfterQ (b c p q : ℕ) (R : ℕ × ℕ) : Bool :=
  decide (belowSeededCut R 3 thirdLimit) &&
    scan b c 2 {p, q} R 3 q (fun r => checkAfterR b c p q r (extendProducts R r))

private def checkAfterP (b c p : ℕ) (R : ℕ × ℕ) : Bool :=
  decide (belowSeededCut R 4 secondLimit) &&
    scan b c 1 {p} R 4 p (fun q => checkAfterQ b c p q (extendProducts R q))

private def checkP (b c p : ℕ) : Bool :=
  if nearFeasible (nearProducts b c) 5 p then checkAfterP b c p (extendProducts (nearProducts b c) p)
  else true

private theorem check_head {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (i : Fin (nearSixCoreList b c 0).length) : checkP b c ((nearSixCoreList b c 0).get i) = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  all_goals fin_cases i <;> decide +kernel

private theorem after_p_checked {b c p : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearSixCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 5 p) :
    checkAfterP b c p (extendProducts (nearProducts b c) p) = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hpCore)
  have hCheck := check_head hb hc i
  rw [hi] at hCheck
  simpa only [checkP, if_pos hpF] using hCheck

private theorem after_q_checked {b c p q : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearSixCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 5 p)
    (hqEligible : nearSixEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 4 q) :
    checkAfterQ b c p q (extendProducts (extendProducts (nearProducts b c) p) q) = true := by
  have hCheck := after_p_checked hb hc hpCore hpF
  rw [checkAfterP] at hCheck
  exact scan_hit (Bool.and_eq_true_iff.mp hCheck).2 hpF.1 hpq hqEligible hqF

private theorem after_r_checked {b c p q r : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearSixCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 5 p)
    (hqEligible : nearSixEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 4 q)
    (hrEligible : nearSixEligible b c 2 {p, q} r)
    (hqr : q < r) (hrF : nearFeasible (extendProducts (extendProducts (nearProducts b c) p) q) 3 r) :
    checkAfterR b c p q r (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) = true := by
  have hCheck := after_q_checked hb hc hpCore hpF hqEligible hpq hqF
  rw [checkAfterQ] at hCheck
  exact scan_hit (Bool.and_eq_true_iff.mp hCheck).2 hqF.1 hqr hrEligible hrF

/-- The tested second cutoff holds at each feasible ordered prefix. -/
theorem second_cut_check {b c p : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearSixCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 5 p) :
    belowSeededCut (extendProducts (nearProducts b c) p) 4 secondLimit := by
  have hCheck := after_p_checked hb hc hpCore hpF
  rw [checkAfterP] at hCheck
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hCheck).1

/-- The tested third cutoff holds at each feasible ordered prefix. -/
theorem third_cut_check {b c p q : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearSixCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 5 p)
    (hqEligible : nearSixEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 4 q) :
    belowSeededCut (extendProducts (extendProducts (nearProducts b c) p) q) 3 thirdLimit := by
  have hCheck := after_q_checked hb hc hpCore hpF hqEligible hpq hqF
  rw [checkAfterQ] at hCheck
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hCheck).1

/-- The tested fourth cutoff holds at each feasible ordered prefix. -/
theorem fourth_cut_check {b c p q r : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearSixCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 5 p)
    (hqEligible : nearSixEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 4 q)
    (hrEligible : nearSixEligible b c 2 {p, q} r)
    (hqr : q < r) (hrF : nearFeasible (extendProducts (extendProducts (nearProducts b c) p) q) 3 r) :
    belowSeededCut (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) 2 fourthLimit := by
  have hCheck := after_r_checked hb hc hpCore hpF hqEligible hpq hqF hrEligible hqr hrF
  rw [checkAfterR] at hCheck
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hCheck).1

/-- The tested fifth cutoff holds at each feasible ordered prefix. -/
theorem fifth_cut_check {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpCore : p ∈ nearSixCoreCandidates b c 0) (hpF : nearFeasible (nearProducts b c) 5 p)
    (hqEligible : nearSixEligible b c 1 {p} q)
    (hpq : p < q) (hqF : nearFeasible (extendProducts (nearProducts b c) p) 4 q)
    (hrEligible : nearSixEligible b c 2 {p, q} r)
    (hqr : q < r) (hrF : nearFeasible (extendProducts (extendProducts (nearProducts b c) p) q) 3 r)
    (hsEligible : nearSixEligible b c 3 {p, q, r} s)
    (hrs : r < s) (hsF : nearFeasible (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) 2 s) :
    belowSeededCut (extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s) 1 fifthLimit := by
  have hCheck := after_r_checked hb hc hpCore hpF hqEligible hpq hqF hrEligible hqr hrF
  rw [checkAfterR] at hCheck
  exact of_decide_eq_true (scan_hit (Bool.and_eq_true_iff.mp hCheck).2 hrF.1 hrs hsEligible hsF)

end OMA.Erdos1052Z11NearSixPrefixChecks
