import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Erdos1052Z11FinitePureTailAtLargeFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PureTailAt600Quintillion

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg one_add_le_B)
open private B weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- The pure successor forms in the tested interval left by the divisors `3`, `5`, and `7`. -/
def lowerCandidates : Finset ℕ :=
  {648147725985517666303, 711669416127005629567, 796393122998761029631,
    811656739243220271103, 891203123230086791167, 997300182433012908031,
    1116028016459427872767}

private def divisor (p : ℕ) : ℕ :=
  if 3 ∣ p then 3 else if 5 ∣ p then 5 else 7

private def cell (p : ℕ) : Bool :=
  if 600000000000000000000 ≤ p ∧ p < 1149339649797187947662 ∧ p ∉ lowerCandidates then
    let d := divisor p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a j : ℕ) : Bool :=
  if 0 < a then cell (2 ^ a * 11 ^ j - 1) else true

private theorem checked : ∀ (a : Fin 70) (j : Fin 21), row a j = true := by
  decide +kernel

/-- A prime with a pure successor in the finite window belongs to the list. -/
private theorem mem_lowerCandidates {p : ℕ} (hp : p.Prime)
    (hLower : 600000000000000000000 ≤ p) (hUpper : p < 1149339649797187947662)
    (hShape : ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) : p ∈ lowerCandidates := by
  obtain ⟨a, j, hEq⟩ := hShape
  have ha : 0 < a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    have hpOdd := hp.eq_two_or_odd.resolve_left (show p ≠ 2 by omega)
    have hOdd : Odd (11 ^ j : ℕ) := (show Odd (11 : ℕ) by decide).pow
    have hMod := Nat.odd_iff.mp hOdd
    rw [ha0, pow_zero, one_mul] at hEq
    rw [← hEq] at hMod
    omega
  have hCap : p + 1 ≤ 1149339649797187947662 := Nat.succ_le_of_lt hUpper
  have ha70 : a < 70 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hEq]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
    exact (by decide : ¬ 2 ^ 70 ≤ 1149339649797187947662)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hj21 : j < 21 := by
    by_contra! h
    have hJ : 11 ^ j ≤ p + 1 := by
      rw [hEq]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
    exact (by decide : ¬ 11 ^ 21 ≤ 1149339649797187947662)
      ((Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h).trans (hJ.trans hCap))
  have hRow := checked ⟨a, ha70⟩ ⟨j, hj21⟩
  change row a j = true at hRow
  simp only [row, if_pos ha] at hRow
  rw [← hEq, Nat.add_sub_cancel] at hRow
  by_contra hOut
  have hCond : 600000000000000000000 ≤ p ∧ p < 1149339649797187947662 ∧ p ∉ lowerCandidates :=
    ⟨hLower, hUpper, hOut⟩
  have hDiv : 2 ≤ divisor p ∧ divisor p < p ∧ divisor p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hCond] using hRow)
  exact Nat.not_prime_of_dvd_of_lt hDiv.2.2 hDiv.1 hDiv.2.1 hp


/-- Include the new finite band and the previously verified upper part of the pure tail. -/
def pureTailBound : ℚ :=
  (∏ r ∈ lowerCandidates, B r) *
    Erdos1052Z11FinitePureTailAtLargeFloor.pureTailBound 1149339649797187947662

/-- The pure successor product at floor `600000000000000000000` is at most `pureTailBound`. -/
theorem pure_prod_le (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime ∧ 600000000000000000000 ≤ p)
    (hShape : ∀ p ∈ R, ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) :
    (∏ p ∈ R, B p) ≤ pureTailBound := by
  let low := R.filter (fun p => p < 1149339649797187947662)
  let high := R.filter (fun p => ¬ p < 1149339649797187947662)
  have hSub : low ⊆ lowerCandidates := by
    intro p hp
    obtain ⟨hpR, hpHi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpPrime, hpLo⟩ := hR p hpR
    exact mem_lowerCandidates hpPrime hpLo hpHi (hShape p hpR)
  have hCandidateLo : ∀ p ∈ lowerCandidates, 2 ≤ p := by decide +kernel
  have hLow : (∏ p ∈ low, B p) ≤ ∏ p ∈ lowerCandidates, B p :=
    Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun p hp => B_nonneg ((by decide : 1 ≤ 2).trans (hCandidateLo p (hSub hp))))
      (fun p hp _ => (weight_one p).trans (one_add_le_B (hCandidateLo p hp)))
  have hHigh : (∏ p ∈ high, B p) ≤
      Erdos1052Z11FinitePureTailAtLargeFloor.pureTailBound 1149339649797187947662 :=
    Erdos1052Z11FinitePureTailAtLargeFloor.pure_prod_le le_rfl high
      (fun p hp => ⟨(hR p (Finset.mem_filter.mp hp).1).1,
        Nat.le_of_not_gt (Finset.mem_filter.mp hp).2⟩)
      (fun p hp => hShape p (Finset.mem_filter.mp hp).1)
  have hHighPos : 0 ≤ ∏ p ∈ high, B p := Finset.prod_nonneg fun p hp =>
    B_nonneg ((by decide : 1 ≤ 1149339649797187947662).trans (Nat.le_of_not_gt (Finset.mem_filter.mp hp).2))
  have hCandidatesPos : 0 ≤ ∏ p ∈ lowerCandidates, B p := Finset.prod_nonneg fun p hp =>
    B_nonneg ((by decide : 1 ≤ 2).trans (hCandidateLo p hp))
  rw [pureTailBound, ← Finset.prod_filter_mul_prod_filter_not R (fun p => p < 1149339649797187947662) B]
  exact mul_le_mul hLow hHigh hHighPos hCandidatesPos

end OMA.Erdos1052Z11PureTailAt600Quintillion
