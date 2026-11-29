import Erdos1052Z11FifthExteriorCandidateCases

namespace OMA.Erdos1052Z11SixExteriorBinaryData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FifthSourceSieve (earlierCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

/-- The fifth-prime candidates below the cutoff used when there are six exterior primes. -/
def sixFifthCandidates (b : ℕ) : Finset ℕ :=
  (fifthCandidates b).filter (fun t => t < 34000000000000000000000)

theorem six_fifth_candidate_counts :
    (sixFifthCandidates 57541523965341613).card = 51 ∧
      (sixFifthCandidates 57541523968855453).card = 46 := by
  decide +kernel

private theorem checked : ∀ b ∈ partners, ∀ t ∈ sixFifthCandidates b,
    132 + (∑ x ∈ (earlierCandidates b).filter (fun x => x < t), (padicValNat 2 (x + 1) - 33)) +
      padicValNat 2 (t + 1) ≤ 206 := by
  decide +kernel

/-- Bound the binary valuation from the fifth successor and any four distinct
earlier candidates by charging each earlier successor 33 plus its excess. -/
theorem first_five_binary_cap {b t : ℕ} {F : Finset ℕ} (hb : b ∈ partners)
    (ht : t ∈ sixFifthCandidates b) (hSub : F ⊆ (earlierCandidates b).filter (fun x => x < t))
    (hCard : F.card = 4) :
    (∑ x ∈ F, padicValNat 2 (x + 1)) + padicValNat 2 (t + 1) ≤ 206 := by
  have hPoint (x : ℕ) (_hx : x ∈ F) :
      padicValNat 2 (x + 1) ≤ 33 + (padicValNat 2 (x + 1) - 33) := by
    omega
  have hExcess : (∑ x ∈ F, (padicValNat 2 (x + 1) - 33)) ≤
      ∑ x ∈ (earlierCandidates b).filter (fun x => x < t), (padicValNat 2 (x + 1) - 33) :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
  calc
    (∑ x ∈ F, padicValNat 2 (x + 1)) + padicValNat 2 (t + 1) ≤
        (∑ x ∈ F, (33 + (padicValNat 2 (x + 1) - 33))) + padicValNat 2 (t + 1) :=
      Nat.add_le_add_right (Finset.sum_le_sum hPoint) _
    _ = 132 + (∑ x ∈ F, (padicValNat 2 (x + 1) - 33)) + padicValNat 2 (t + 1) := by
      simp [Finset.sum_add_distrib, hCard]
    _ ≤ 132 + (∑ x ∈ (earlierCandidates b).filter (fun x => x < t), (padicValNat 2 (x + 1) - 33)) +
          padicValNat 2 (t + 1) :=
      Nat.add_le_add_right (Nat.add_le_add_left hExcess _) _
    _ ≤ 206 := checked b hb t ht

/-- The successor factors of either original 45-prime core contribute 379
to the binary valuation. -/
theorem core_binary_sum {b : ℕ} (hb : b ∈ partners) :
    (∑ x ∈ coreWith2179742219647188991 b, padicValNat 2 (x + 1)) = 379 := by
  have hCheck : ∀ b ∈ partners,
      (∑ x ∈ coreWith2179742219647188991 b, padicValNat 2 (x + 1)) = 379 := by
    decide +kernel
  exact hCheck b hb

end OMA.Erdos1052Z11SixExteriorBinaryData
