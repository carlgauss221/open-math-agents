import Erdos1052Z11SixthExteriorCandidateCases

namespace OMA.Erdos1052Z11EightExteriorBinaryData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FifthSourceSieve (earlierCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

/-- Fifth candidates below the cutoff for the eight-exterior-prime case. -/
def eightFifthCandidates (b : ℕ) : Finset ℕ :=
  (fifthCandidates b).filter (fun t => t < 67000000000000000000000)

/-- Sixth candidates below the cutoff for the eight-exterior-prime case. -/
def eightSixthCandidates (b : ℕ) : Finset ℕ :=
  (sixthCandidates b).filter (fun u => u < 1100000000000000000000000)

theorem eight_fifth_candidate_counts :
    (eightFifthCandidates 57541523965341613).card = 61 ∧
      (eightFifthCandidates 57541523968855453).card = 57 := by
  decide +kernel

theorem eight_sixth_candidate_counts :
    (eightSixthCandidates 57541523965341613).card = 113 ∧
      (eightSixthCandidates 57541523968855453).card = 104 := by
  decide +kernel

private def firstFiveBound (b t : ℕ) : ℕ :=
  132 + (∑ x ∈ (earlierCandidates b).filter (fun x => x < t), (padicValNat 2 (x + 1) - 33)) +
    padicValNat 2 (t + 1)

private theorem checked_sixth : ∀ b ∈ partners, ∀ u ∈ eightSixthCandidates b,
    padicValNat 2 (u + 1) ≤ 58 := by
  decide +kernel

private theorem checked_ordered : ∀ b ∈ partners, ∀ t ∈ eightFifthCandidates b,
    193 < firstFiveBound b t → ∀ u ∈ eightSixthCandidates b, t < u →
      firstFiveBound b t + padicValNat 2 (u + 1) ≤ 251 := by
  decide +kernel

/-- Charge each of the first four successors 33 plus any excess, then use the
order of the fifth and sixth primes when the separate bounds leave a larger sum. -/
theorem first_six_binary_cap {b t u : ℕ} {F : Finset ℕ} (hb : b ∈ partners)
    (ht : t ∈ eightFifthCandidates b) (hu : u ∈ eightSixthCandidates b) (htu : t < u)
    (hSub : F ⊆ (earlierCandidates b).filter (fun x => x < t)) (hCard : F.card = 4) :
    (∑ x ∈ F, padicValNat 2 (x + 1)) + padicValNat 2 (t + 1) + padicValNat 2 (u + 1) ≤ 251 := by
  have hPoint (x : ℕ) (_hx : x ∈ F) :
      padicValNat 2 (x + 1) ≤ 33 + (padicValNat 2 (x + 1) - 33) := by
    omega
  have hExcess : (∑ x ∈ F, (padicValNat 2 (x + 1) - 33)) ≤
      ∑ x ∈ (earlierCandidates b).filter (fun x => x < t), (padicValNat 2 (x + 1) - 33) :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
  have hFirstFive : (∑ x ∈ F, padicValNat 2 (x + 1)) + padicValNat 2 (t + 1) ≤
      firstFiveBound b t := by
    calc
      (∑ x ∈ F, padicValNat 2 (x + 1)) + padicValNat 2 (t + 1) ≤
          (∑ x ∈ F, (33 + (padicValNat 2 (x + 1) - 33))) + padicValNat 2 (t + 1) :=
        Nat.add_le_add_right (Finset.sum_le_sum hPoint) _
      _ = 132 + (∑ x ∈ F, (padicValNat 2 (x + 1) - 33)) + padicValNat 2 (t + 1) := by
        simp [Finset.sum_add_distrib, hCard]
      _ ≤ firstFiveBound b t :=
        Nat.add_le_add_right (Nat.add_le_add_left hExcess _) _
  have hBound : firstFiveBound b t + padicValNat 2 (u + 1) ≤ 251 := by
    by_cases h : 193 < firstFiveBound b t
    · exact checked_ordered b hb t ht h u hu htu
    · have hSixth := checked_sixth b hb u hu
      omega
  exact (Nat.add_le_add_right hFirstFive _).trans hBound

end OMA.Erdos1052Z11EightExteriorBinaryData
