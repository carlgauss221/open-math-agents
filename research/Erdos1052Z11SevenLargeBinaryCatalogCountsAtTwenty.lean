import Erdos1052Z11NearTwentyBinaryHalfCatalog
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace OMA.Erdos1052Z11SevenLargeBinaryCatalogCountsAtTwenty

open OMA.Erdos1052Z11NearTwentyBinaryHalfCatalog (nearTwentyBinaryHalfIndices)

set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

/-- The catalog half-indices whose binary exponent is at most `cap`. -/
def binaryHalfIndicesUpTo (cap : ℕ) : List ℕ :=
  nearTwentyBinaryHalfIndices.filter (fun s => decide (2 * s ≤ cap))

@[simp] theorem mem_binary_half_indices_up_to {s cap : ℕ} :
    s ∈ binaryHalfIndicesUpTo cap ↔ s ∈ nearTwentyBinaryHalfIndices ∧ 2 * s ≤ cap := by
  simp [binaryHalfIndicesUpTo]

private theorem binary_catalog_increasing : nearTwentyBinaryHalfIndices.IsChain (· < ·) := by
  decide +kernel

theorem binary_half_indices_up_to_nodup (cap : ℕ) : (binaryHalfIndicesUpTo cap).Nodup :=
  List.Nodup.filter _ (List.isChain_iff_pairwise.mp binary_catalog_increasing).nodup

theorem binary_half_indices_up_to_32934_length : (binaryHalfIndicesUpTo 32934).length = 156 := by
  decide +kernel

theorem binary_half_indices_up_to_33250_length : (binaryHalfIndicesUpTo 33250).length = 158 := by
  decide +kernel

theorem binary_half_indices_up_to_34746_length : (binaryHalfIndicesUpTo 34746).length = 167 := by
  decide +kernel

theorem binary_half_indices_up_to_35310_length : (binaryHalfIndicesUpTo 35310).length = 175 := by
  decide +kernel

theorem binary_half_indices_up_to_48798_length : (binaryHalfIndicesUpTo 48798).length = 314 := by
  decide +kernel

theorem binary_half_indices_up_to_49278_length : (binaryHalfIndicesUpTo 49278).length = 315 := by
  decide +kernel

theorem binary_half_indices_up_to_54890_length : (binaryHalfIndicesUpTo 54890).length = 379 := by
  decide +kernel

theorem binary_half_indices_up_to_55586_length : (binaryHalfIndicesUpTo 55586).length = 383 := by
  decide +kernel

theorem binary_half_indices_up_to_56730_length : (binaryHalfIndicesUpTo 56730).length = 393 := by
  decide +kernel

theorem binary_half_indices_up_to_57290_length : (binaryHalfIndicesUpTo 57290).length = 401 := by
  decide +kernel

#print axioms mem_binary_half_indices_up_to
#print axioms binary_half_indices_up_to_nodup
#print axioms binary_half_indices_up_to_32934_length
#print axioms binary_half_indices_up_to_33250_length
#print axioms binary_half_indices_up_to_34746_length
#print axioms binary_half_indices_up_to_35310_length
#print axioms binary_half_indices_up_to_48798_length
#print axioms binary_half_indices_up_to_49278_length
#print axioms binary_half_indices_up_to_54890_length
#print axioms binary_half_indices_up_to_55586_length
#print axioms binary_half_indices_up_to_56730_length
#print axioms binary_half_indices_up_to_57290_length

end OMA.Erdos1052Z11SevenLargeBinaryCatalogCountsAtTwenty
