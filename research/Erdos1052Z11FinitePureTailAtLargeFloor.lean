import Erdos1052Z11PureSuccessorsAtSupplyingPair
import Erdos1052Z11PureSuccessorTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FinitePureTailAtLargeFloor

open scoped BigOperators
open OMA.Erdos1052Z11PureSuccessorsAtSupplyingPair (finitePureCandidates mem_finitePureCandidates)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg one_add_le_B)
open private B weight_one from Erdos1052Z11Without240283

/-- Retain the finite candidates at or above the chosen floor and use the same high tail. -/
def pureTailBound (L : ℕ) : ℚ :=
  (∏ r ∈ finitePureCandidates.filter (fun r => L ≤ r), B r) *
    (1 / (1 - tailDelta 100000000000000000000000 23))

/-- The finite sieve and the geometric tail bound apply at every higher floor. -/
theorem pure_prod_le {L : ℕ} (hL : 1149339649797187947662 ≤ L) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ L ≤ p)
    (hShape : ∀ p ∈ R, ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) :
    (∏ p ∈ R, B p) ≤ pureTailBound L := by
  let small := R.filter (fun p => p < 100000000000000000000000)
  let large := R.filter (fun p => ¬ p < 100000000000000000000000)
  let finite := finitePureCandidates.filter (fun p => L ≤ p)
  have hL2 : 2 ≤ L := (by decide : 2 ≤ 1149339649797187947662).trans hL
  have hSub : small ⊆ finite := by
    intro p hp
    obtain ⟨hpR, hpHi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpLo⟩ := hR p hpR
    exact Finset.mem_filter.mpr ⟨mem_finitePureCandidates hPrime (hL.trans hpLo) hpHi
      (hShape p hpR), hpLo⟩
  have hFiniteLo (r : ℕ) (hr : r ∈ finite) : 2 ≤ r := hL2.trans (Finset.mem_filter.mp hr).2
  have hSmall : (∏ p ∈ small, B p) ≤ ∏ r ∈ finite, B r :=
    Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun r hr => B_nonneg ((by decide : 1 ≤ 2).trans (hFiniteLo r (hSub hr))))
      (fun r hr _ => (weight_one r).trans (one_add_le_B (hFiniteLo r hr)))
  have hLarge : (∏ p ∈ large, B p) ≤ 1 / (1 - tailDelta 100000000000000000000000 23) :=
    pure_successor_prod_le (by decide) (fun _ hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun p hp => hShape p (Finset.mem_filter.mp hp).1) (by decide +kernel)
  have hLargePos : 0 ≤ ∏ p ∈ large, B p := Finset.prod_nonneg fun p hp =>
    B_nonneg ((by decide : 1 ≤ 2).trans (hL2.trans ((hR p (Finset.mem_filter.mp hp).1).2)))
  have hFinitePos : 0 ≤ ∏ p ∈ finite, B p := Finset.prod_nonneg fun p hp =>
    B_nonneg ((by decide : 1 ≤ 2).trans (hFiniteLo p hp))
  rw [pureTailBound, ← Finset.prod_filter_mul_prod_filter_not R (fun p => p < 100000000000000000000000) B]
  exact mul_le_mul hSmall hLarge hLargePos hFinitePos

end OMA.Erdos1052Z11FinitePureTailAtLargeFloor
