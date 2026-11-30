import Erdos1052Z11NearFourthPureSieve
import Erdos1052Z11ExtendedPrimePureTail
import Erdos1052Z11PureSuccessorsTo29
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourthPureTail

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

private theorem high_pure_prod_le (T : Finset ℕ)
    (hT : ∀ x ∈ T, x.Prime ∧ 10 ^ 25 ≤ x)
    (hShape : ∀ x ∈ T, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) :
    (∏ x ∈ T, B x) ≤ 1 / (1 - (1 : ℚ) / (4 * 10 ^ 24)) := by
  let small := T.filter fun x => x < 10 ^ 29
  let large := T.filter fun x => ¬ x < 10 ^ 29
  let finite := nearFourthPureCandidates ∪ pureCandidatesTo29
  have hSub : small ⊆ finite := by
    intro x hx
    obtain ⟨hxT, hxHi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxPrime, hxLo⟩ := hT x hxT
    by_cases hMiddle : x < 12 * 10 ^ 26
    · exact Finset.mem_union_left _ (near_fourth_pure_candidate hxPrime hxLo hMiddle (hShape x hxT))
    · exact Finset.mem_union_right _ (pure_candidate_to29 hxPrime (Nat.le_of_not_gt hMiddle) hxHi (hShape x hxT))
  have hFiniteLo : ∀ x ∈ finite, 2 ≤ x := by decide +kernel
  have hSmall : (∏ x ∈ small, B x) ≤ ∏ x ∈ finite, B x :=
    Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun x hx => zero_le_one.trans (B_ge_one (hFiniteLo x (hSub hx))))
      (fun x hx _ => B_ge_one (hFiniteLo x hx))
  have hLarge : (∏ x ∈ large, B x) ≤ 1 / (1 - tailDelta (10 ^ 29) 29) :=
    pure_successor_prod_le (by decide) (fun _ hx => Nat.le_of_not_gt (Finset.mem_filter.mp hx).2)
      (fun x hx => hShape x (Finset.mem_filter.mp hx).1) (by decide +kernel)
  have hLargeNonneg : 0 ≤ ∏ x ∈ large, B x :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (B_ge_one (hT x (Finset.mem_filter.mp hx).1).1.two_le)
  have hFiniteNonneg : 0 ≤ ∏ x ∈ finite, B x :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (B_ge_one (hFiniteLo x hx))
  have hCap : (∏ x ∈ finite, B x) * (1 / (1 - tailDelta (10 ^ 29) 29)) ≤
      1 / (1 - (1 : ℚ) / (4 * 10 ^ 24)) := by decide +kernel
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => x < 10 ^ 29) B]
  exact (mul_le_mul hSmall hLarge hLargeNonneg hFiniteNonneg).trans hCap

/-- At most four pure successors lie below 10^25, and the rest satisfy the refined tail bound. -/
theorem near_fourth_pure_prod_le {L : ℕ} (hL : 1149339649797187947662 ≤ L) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x.Prime ∧ L ≤ x)
    (hShape : ∀ x ∈ T, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) :
    (∏ x ∈ T, B x) ≤ B L ^ 4 * (1 / (1 - (1 : ℚ) / (4 * 10 ^ 24))) := by
  let small := T.filter fun x => x < 10 ^ 25
  let large := T.filter fun x => ¬ x < 10 ^ 25
  have hLTwo : 2 ≤ L := (by decide : 2 ≤ 1149339649797187947662).trans hL
  have hSub : small ⊆ extendedPureCandidates := by
    intro x hx
    obtain ⟨hxT, hxHi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxPrime, hxLo⟩ := hT x hxT
    by_cases hLow : x < 10 ^ 23
    · exact Finset.mem_insert_of_mem (mem_primePureCandidates hxPrime
        (mem_finitePureCandidates hxPrime (hL.trans hxLo) hLow (hShape x hxT)))
    · exact Finset.mem_insert.mpr (Or.inl (high_pure_candidate hxPrime (Nat.le_of_not_gt hLow) hxHi (hShape x hxT)))
  have hCard : small.card ≤ 4 := (Finset.card_le_card hSub).trans (by decide +kernel)
  have hSmall : (∏ x ∈ small, B x) ≤ B L ^ 4 := calc
    _ ≤ ∏ _x ∈ small, B L := Finset.prod_le_prod
      (fun x hx => zero_le_one.trans (B_ge_one (hT x (Finset.mem_filter.mp hx).1).1.two_le))
      (fun x hx => B_anti hLTwo (hT x (Finset.mem_filter.mp hx).1).2)
    _ = B L ^ small.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (B_ge_one hLTwo) hCard
  have hLarge := high_pure_prod_le large
    (fun x hx => ⟨(hT x (Finset.mem_filter.mp hx).1).1, Nat.le_of_not_gt (Finset.mem_filter.mp hx).2⟩)
    (fun x hx => hShape x (Finset.mem_filter.mp hx).1)
  have hLargeNonneg : 0 ≤ ∏ x ∈ large, B x :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (B_ge_one (hT x (Finset.mem_filter.mp hx).1).1.two_le)
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => x < 10 ^ 25) B]
  exact mul_le_mul hSmall hLarge hLargeNonneg (pow_nonneg (zero_le_one.trans (B_ge_one hLTwo)) 4)

end OMA.Erdos1052Z11NearFourthPureTail
