import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1

namespace OMA.Erdos1052MultiFactorsBound

open scoped BigOperators

/-- Pairwise disjoint images require space for each nonempty image and
at least one additional point for each image with two or more elements. -/
theorem multi_add_card_le_empty_add_card_of_disjoint {P T : Finset ℕ} (F : ℕ → Finset ℕ)
    (hSub : ∀ p ∈ P, F p ⊆ T)
    (hDisjoint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (F p) (F q)) :
    (P.filter (fun p => 2 ≤ (F p).card)).card + P.card ≤
      (P.filter (fun p => (F p).card = 0)).card + T.card := by
  have hPairwise : (P : Set ℕ).PairwiseDisjoint F := by
    intro p hp q hq hne
    exact hDisjoint p hp q hq hne
  have hUnion : P.biUnion F ⊆ T := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ := Finset.mem_biUnion.mp hq
    exact hSub p hp hpq
  have hTotal : (∑ p ∈ P, (F p).card) ≤ T.card := by
    rw [← Finset.card_biUnion hPairwise]
    exact Finset.card_le_card hUnion
  have count (Q : ℕ → Prop) [DecidablePred Q] :
      (∑ p ∈ P, if Q p then (1 : ℕ) else 0) = (P.filter Q).card := by
    rw [← Finset.sum_filter]
    simp
  have hLower :
      (∑ p ∈ P, if 0 < (F p).card then (1 : ℕ) else 0) +
      (∑ p ∈ P, if 2 ≤ (F p).card then (1 : ℕ) else 0) ≤ ∑ p ∈ P, (F p).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    split_ifs <;> omega
  have hPartition :
      (∑ p ∈ P, if 0 < (F p).card then (1 : ℕ) else 0) +
      (∑ p ∈ P, if (F p).card = 0 then (1 : ℕ) else 0) = P.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _p ∈ P, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> omega
      _ = _ := by simp
  have hBound := hLower.trans hTotal
  rw [count (fun p => 0 < (F p).card), count (fun p => 2 ≤ (F p).card)] at hBound
  rw [count (fun p => 0 < (F p).card), count (fun p => (F p).card = 0)] at hPartition
  omega

/-- Within the index set itself, the number of images with at least two elements
is at most the number of empty images. -/
theorem multi_le_empty_of_disjoint {P : Finset ℕ} (F : ℕ → Finset ℕ)
    (hSub : ∀ p ∈ P, F p ⊆ P)
    (hDisjoint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (F p) (F q)) :
    (P.filter (fun p => 2 ≤ (F p).card)).card ≤
      (P.filter (fun p => (F p).card = 0)).card := by
  exact Nat.le_of_add_le_add_right (multi_add_card_le_empty_add_card_of_disjoint F hSub hDisjoint)

end OMA.Erdos1052MultiFactorsBound
