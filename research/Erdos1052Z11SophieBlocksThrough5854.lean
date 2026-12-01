import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Erdos1052Z11CompositeSeedBlocksThrough2558

namespace OMA.Erdos1052Z11SophieBlocksThrough5854

open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294 (binary_sophie_composite_blocks_through_1294)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough2558 (binary_sophie_composite_blocks_through_2558)
open OMA.Erdos1052Z11EarlyBinarySophieComposites (binary_sophie_plus_composite_at_3041)

set_option maxRecDepth 16000
set_option maxHeartbeats 5600000
set_option exponentiation.threshold 6800

/-- The retained binary half-indices through the cutoff 5854. -/
def binaryHalvesThrough5854 : List ℕ :=
  [2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251, 3761, 4019,
    4153, 4243, 4339, 4561, 5081, 5147, 5227, 5323, 5419, 5827]

/-- The half-indices through 5854 with certificates for both blocks. -/
def bothCompositeBinaryHalvesThrough5854 : List ℕ :=
  [2657, 2659, 2897, 2971, 3011, 3083, 3217, 3251, 3761, 4019,
    4153, 4243, 4339, 4561, 5081, 5227, 5419, 5827]

theorem near_eighteen_binary_half_catalog_through_5854 :
    nearEighteenBinaryHalfIndices.filter (fun s => decide (s ≤ 5854)) =
      binaryHalvesThrough5854 := by
  decide +kernel

theorem near_eighteen_binary_half_mem_through_5854 {s : ℕ}
    (hs : s ∈ nearEighteenBinaryHalfIndices) (hHi : s ≤ 5854) : s ∈ binaryHalvesThrough5854 := by
  rw [← near_eighteen_binary_half_catalog_through_5854]
  exact List.mem_filter.mpr ⟨hs, decide_eq_true hHi⟩

theorem binary_half_catalog_counts_through_5854 :
    binaryHalvesThrough5854.length = 21 ∧ bothCompositeBinaryHalvesThrough5854.length = 18 := by
  decide

theorem binary_half_catalog_cases_through_5854 {s : ℕ} (hs : s ∈ binaryHalvesThrough5854) :
    s ∈ bothCompositeBinaryHalvesThrough5854 ∨ s = 3041 ∨ s = 5147 ∨ s = 5323 :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : binaryHalvesThrough5854.all
    (fun k => decide (k ∈ bothCompositeBinaryHalvesThrough5854 ∨
      k = 3041 ∨ k = 5147 ∨ k = 5323)) = true) s hs)

private theorem both_catalog_properties {s : ℕ} (hs : s ∈ bothCompositeBinaryHalvesThrough5854) :
    s ∈ binaryHalvesThrough5854 ∧ s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323 :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : bothCompositeBinaryHalvesThrough5854.all
    (fun k => decide (k ∈ binaryHalvesThrough5854 ∧ k ≠ 3041 ∧ k ≠ 5147 ∧ k ≠ 5323)) = true) s hs)

/-- The existing Sophie certificates give at least one composite block at
all 21 retained indices, and both blocks on the displayed sublist. -/
theorem binary_sophie_composite_cases_through_5854 {s : ℕ} (hs : s ∈ binaryHalvesThrough5854) :
    ∃ A B : ℕ, A * B = (2 ^ (2 * s) + 1) / 5 ∧ 10 ^ 361 < A ∧ 10 ^ 361 < B ∧
      (¬ A.Prime ∨ ¬ B.Prime) ∧
      (s ∈ bothCompositeBinaryHalvesThrough5854 → ¬ A.Prime ∧ ¬ B.Prime) := by
  have hCover : s ∈ binaryHalvesThrough1294 ∨ s ∈ binaryHalvesThrough2558 ∨ s = 3041 :=
    of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : binaryHalvesThrough5854.all
      (fun k => decide (k ∈ binaryHalvesThrough1294 ∨ k ∈ binaryHalvesThrough2558 ∨
        k = 3041)) = true) s hs)
  rcases hCover with hEarly | hLate | rfl
  · obtain ⟨A, B, hProd, hA, hB, hCompA, hCompB⟩ := binary_sophie_composite_blocks_through_1294 hEarly
    exact ⟨A, B, hProd, hA, hB, Or.inl hCompA, fun _ => ⟨hCompA, hCompB⟩⟩
  · obtain ⟨A, B, hProd, hA, hB, hComp, hBoth⟩ := binary_sophie_composite_blocks_through_2558 hLate
    exact ⟨A, B, hProd, hA, hB, hComp, fun hMem => hBoth (both_catalog_properties hMem).2.2⟩
  · obtain ⟨A, B, hProd, hA, hB, hCompA⟩ := binary_sophie_plus_composite_at_3041
    exact ⟨A, B, hProd, hA, hB, Or.inl hCompA, fun hMem =>
      ((both_catalog_properties hMem).2.1 rfl).elim⟩

theorem binary_sophie_composite_blocks_through_5854 {s : ℕ}
    (hs : s ∈ bothCompositeBinaryHalvesThrough5854) :
    ∃ A B : ℕ, A * B = (2 ^ (2 * s) + 1) / 5 ∧ 10 ^ 361 < A ∧ 10 ^ 361 < B ∧
      ¬ A.Prime ∧ ¬ B.Prime := by
  obtain ⟨A, B, hProd, hA, hB, _, hBoth⟩ :=
    binary_sophie_composite_cases_through_5854 (both_catalog_properties hs).1
  exact ⟨A, B, hProd, hA, hB, hBoth hs⟩

#print axioms near_eighteen_binary_half_catalog_through_5854
#print axioms near_eighteen_binary_half_mem_through_5854
#print axioms binary_half_catalog_counts_through_5854
#print axioms binary_half_catalog_cases_through_5854
#print axioms binary_sophie_composite_cases_through_5854
#print axioms binary_sophie_composite_blocks_through_5854

end OMA.Erdos1052Z11SophieBlocksThrough5854
