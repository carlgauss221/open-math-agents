import Erdos1052Z11PureTailAt600Quintillion
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PureTailAt900Quintillion

open scoped BigOperators
open OMA.Erdos1052Z11PureTailAt600Quintillion (lowerCandidates)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg one_add_le_B)
open private mem_lowerCandidates from Erdos1052Z11PureTailAt600Quintillion
open private B weight_one from Erdos1052Z11Without240283

/-- Filter the established lower band at `900000000000000000000` and retain the upper bound. -/
def pureTailBound : ℚ :=
  (∏ r ∈ lowerCandidates.filter (fun r => 900000000000000000000 ≤ r), B r) *
    Erdos1052Z11FinitePureTailAtLargeFloor.pureTailBound 1149339649797187947662

/-- The pure successor product at floor `900000000000000000000` is at most `pureTailBound`. -/
theorem pure_prod_le (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime ∧ 900000000000000000000 ≤ p)
    (hShape : ∀ p ∈ R, ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) :
    (∏ p ∈ R, B p) ≤ pureTailBound := by
  let low := R.filter (fun p => p < 1149339649797187947662)
  let high := R.filter (fun p => ¬ p < 1149339649797187947662)
  let allowed := lowerCandidates.filter (fun r => 900000000000000000000 ≤ r)
  have hSub : low ⊆ allowed := by
    intro p hp
    obtain ⟨hpR, hpHi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpPrime, hpLo⟩ := hR p hpR
    have h600 : 600000000000000000000 ≤ p := (by decide :
      600000000000000000000 ≤ 900000000000000000000).trans hpLo
    exact Finset.mem_filter.mpr ⟨mem_lowerCandidates hpPrime h600 hpHi (hShape p hpR), hpLo⟩
  have hAllowedLo (p : ℕ) (hp : p ∈ allowed) : 2 ≤ p :=
    (by decide : 2 ≤ 900000000000000000000).trans (Finset.mem_filter.mp hp).2
  have hLow : (∏ p ∈ low, B p) ≤ ∏ p ∈ allowed, B p :=
    Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun p hp => B_nonneg ((by decide : 1 ≤ 2).trans (hAllowedLo p (hSub hp))))
      (fun p hp _ => (weight_one p).trans (one_add_le_B (hAllowedLo p hp)))
  have hHigh : (∏ p ∈ high, B p) ≤
      Erdos1052Z11FinitePureTailAtLargeFloor.pureTailBound 1149339649797187947662 :=
    Erdos1052Z11FinitePureTailAtLargeFloor.pure_prod_le le_rfl high
      (fun p hp => ⟨(hR p (Finset.mem_filter.mp hp).1).1,
        Nat.le_of_not_gt (Finset.mem_filter.mp hp).2⟩)
      (fun p hp => hShape p (Finset.mem_filter.mp hp).1)
  have hHighPos : 0 ≤ ∏ p ∈ high, B p := Finset.prod_nonneg fun p hp =>
    B_nonneg ((by decide : 1 ≤ 1149339649797187947662).trans (Nat.le_of_not_gt (Finset.mem_filter.mp hp).2))
  have hAllowedPos : 0 ≤ ∏ p ∈ allowed, B p := Finset.prod_nonneg fun p hp =>
    B_nonneg ((by decide : 1 ≤ 2).trans (hAllowedLo p hp))
  rw [pureTailBound, ← Finset.prod_filter_mul_prod_filter_not R (fun p => p < 1149339649797187947662) B]
  exact mul_le_mul hLow hHigh hHighPos hAllowedPos

end OMA.Erdos1052Z11PureTailAt900Quintillion
