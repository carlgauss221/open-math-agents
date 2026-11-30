import Erdos1052Z11NearFourthPureTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFifthPureTail

open scoped BigOperators
open OMA.Erdos1052Z11NearFourthPureSieve (nearFourthPureCandidates near_fourth_pure_candidate)
open OMA.Erdos1052Z11ExtendedPrimePureTail (extendedPureCandidates high_pure_candidate)
open OMA.Erdos1052Z11PrimePureTail (mem_primePureCandidates)
open OMA.Erdos1052Z11PureSuccessorsAtSupplyingPair (mem_finitePureCandidates)
open OMA.Erdos1052Z11PureSuccessorsTo29 (pureCandidatesTo29 pure_candidate_to29)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)
open private B from Erdos1052Z11Without240283
open private B_ge_one from Erdos1052Z11PrimePureTail

/-- The combined finite catalogs before the geometric tail at 10^29. -/
def nearFifthPureCandidates : Finset ℕ :=
  extendedPureCandidates ∪ (nearFourthPureCandidates ∪ pureCandidatesTo29)

theorem near_fifth_pure_candidates_card : nearFifthPureCandidates.card = 16 := by
  decide +kernel

private theorem mem_near_fifth_pure_candidates {x : ℕ} (hx : x.Prime)
    (hxLo : 1149339649797187947662 ≤ x) (hxHi : x < 10 ^ 29)
    (hShape : ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) : x ∈ nearFifthPureCandidates := by
  by_cases hLow : x < 10 ^ 25
  · apply Finset.mem_union_left _
    by_cases hSmall : x < 10 ^ 23
    · exact Finset.mem_insert_of_mem (mem_primePureCandidates hx (mem_finitePureCandidates hx hxLo hSmall hShape))
    · exact Finset.mem_insert.mpr (Or.inl (high_pure_candidate hx (Nat.le_of_not_gt hSmall) hLow hShape))
  · apply Finset.mem_union_right _
    by_cases hMiddle : x < 12 * 10 ^ 26
    · exact Finset.mem_union_left _ (near_fourth_pure_candidate hx (Nat.le_of_not_gt hLow) hMiddle hShape)
    · exact Finset.mem_union_right _ (pure_candidate_to29 hx (Nat.le_of_not_gt hMiddle) hxHi hShape)

/-- Bound the finite part by sixteen factors at the chosen floor, then use the geometric tail. -/
theorem near_fifth_pure_prod_le {L : ℕ} (hL : 1149339649797187947662 ≤ L) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x.Prime ∧ L ≤ x)
    (hShape : ∀ x ∈ T, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) :
    (∏ x ∈ T, B x) ≤ B L ^ 16 * (1 / (1 - tailDelta (10 ^ 29) 29)) := by
  let small := T.filter fun x => x < 10 ^ 29
  let large := T.filter fun x => ¬ x < 10 ^ 29
  have hLTwo : 2 ≤ L := (by decide : 2 ≤ 1149339649797187947662).trans hL
  have hSub : small ⊆ nearFifthPureCandidates := by
    intro x hx
    obtain ⟨hxT, hxHi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxPrime, hxLo⟩ := hT x hxT
    exact mem_near_fifth_pure_candidates hxPrime (hL.trans hxLo) hxHi (hShape x hxT)
  have hCard : small.card ≤ 16 := by simpa only [near_fifth_pure_candidates_card] using Finset.card_le_card hSub
  have hNonneg {x : ℕ} (hx : x ∈ T) : 0 ≤ B x := zero_le_one.trans (B_ge_one (hT x hx).1.two_le)
  have hSmall : (∏ x ∈ small, B x) ≤ B L ^ 16 := calc
    _ ≤ ∏ _x ∈ small, B L := Finset.prod_le_prod
      (fun _ hx => hNonneg (Finset.mem_filter.mp hx).1)
      (fun x hx => B_anti hLTwo (hT x (Finset.mem_filter.mp hx).1).2)
    _ = B L ^ small.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (B_ge_one hLTwo) hCard
  have hLarge : (∏ x ∈ large, B x) ≤ 1 / (1 - tailDelta (10 ^ 29) 29) :=
    pure_successor_prod_le (by decide) (fun _ hx => Nat.le_of_not_gt (Finset.mem_filter.mp hx).2)
      (fun x hx => hShape x (Finset.mem_filter.mp hx).1) (by decide +kernel)
  have hLargeNonneg : 0 ≤ ∏ x ∈ large, B x := Finset.prod_nonneg fun _ hx => hNonneg (Finset.mem_filter.mp hx).1
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => x < 10 ^ 29) B]
  exact mul_le_mul hSmall hLarge hLargeNonneg (pow_nonneg (zero_le_one.trans (B_ge_one hLTwo)) 16)

end OMA.Erdos1052Z11NearFifthPureTail
