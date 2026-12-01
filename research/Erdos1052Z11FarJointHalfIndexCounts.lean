import Erdos1052Z11FarJointHalfIndexRowsChecked

namespace OMA.Erdos1052Z11FarJointHalfIndexCatalog

open OMA.Erdos1052Z11FarMiddleBinaryCatalog
  (farMiddleBinaryHalfIndices far_middle_binary_catalog_nodup)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem far_joint_half_index_pair_length : farJointHalfIndexPairs.length = 842 := by
  decide +kernel

private def pairKey (p : ℕ × ℕ) : ℕ := p.2 * 30000 + p.1

theorem far_joint_half_index_pair_nodup : farJointHalfIndexPairs.Nodup := by
  have hChain : (farJointHalfIndexPairs.map pairKey).IsChain (· < ·) := by decide +kernel
  exact List.Nodup.of_map pairKey ((List.isChain_iff_pairwise.mp hChain).imp Nat.ne_of_lt)

theorem far_joint_half_index_pair_bounds {s t : ℕ} (hp : (s, t) ∈ farJointHalfIndexPairs) :
    13619 ≤ s ∧ t ≤ 3391 :=
  of_decide_eq_true (List.all_eq_true.mp far_joint_pair_bounds_checked (s, t) hp)

private def binaryProjectionCandidates : List ℕ :=
  farMiddleBinaryHalfIndices.filter (fun s => decide (13619 ≤ s))

private theorem binary_representatives_eq :
    farJointBinaryRepresentativePairs.map Prod.fst = binaryProjectionCandidates := by
  decide +kernel

private theorem binary_projection_eq :
    (farJointHalfIndexPairs.map Prod.fst).toFinset = binaryProjectionCandidates.toFinset := by
  ext s
  simp only [List.mem_toFinset]
  constructor
  · intro hMem
    obtain ⟨⟨s', t⟩, hp, hs⟩ := List.mem_map.mp hMem
    change s' = s at hs
    subst s'
    have hsLo := (far_joint_half_index_pair_bounds hp).1
    obtain ⟨row, hRow, hEntry⟩ := List.mem_flatMap.mp hp
    obtain ⟨a, hEntry, hPair⟩ := List.mem_map.mp hEntry
    have ha : a = s := (Prod.mk.inj hPair).1
    subst a
    have hEq : farJointComputedBinaryIndices row = row.binaryIndices :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp far_joint_half_index_rows_checked row hRow)).2
    have hs : s ∈ farJointComputedBinaryIndices row := hEq.symm ▸ hEntry
    simp only [farJointComputedBinaryIndices, List.mem_filter, decide_eq_true_eq] at hs
    exact List.mem_filter.mpr ⟨hs.1.1, decide_eq_true hsLo⟩
  · intro hs
    rw [← binary_representatives_eq] at hs
    obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hs
    exact List.mem_map.mpr ⟨p, far_joint_binary_representative_pairs_subset hp, hEq⟩

/-- The catalog has 842 pairs with 213 binary and 68 eleven half-indices. -/
theorem far_joint_half_index_pair_counts :
    farJointHalfIndexPairs.toFinset.card = 842 ∧
    (farJointHalfIndexPairs.map Prod.fst).toFinset.card = 213 ∧
    (farJointHalfIndexPairs.map Prod.snd).toFinset.card = 68 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (List.toFinset_card_of_nodup far_joint_half_index_pair_nodup).trans
      far_joint_half_index_pair_length
  · have hNodup : binaryProjectionCandidates.Nodup :=
      List.filter_sublist.nodup far_middle_binary_catalog_nodup
    rw [binary_projection_eq, List.toFinset_card_of_nodup hNodup]
    decide +kernel
  · decide +kernel

#print axioms far_joint_half_index_pair_counts
#print axioms far_joint_half_index_pair_bounds

end OMA.Erdos1052Z11FarJointHalfIndexCatalog
