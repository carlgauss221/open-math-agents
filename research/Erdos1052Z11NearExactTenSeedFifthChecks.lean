import Erdos1052Z11NearExactTenSeedFifthTable
import Erdos1052Z11NearFifthSourceCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeedFifthCover

open OMA.Erdos1052Z11NearFifthSourceCandidates (nearFifthSourceCandidates)
open private sourceCandidateAt from Erdos1052Z11NearFifthSourceCandidates

private def fifthSourceList (d : ℕ) : List ℕ :=
  (List.range 25).flatMap fun i => (List.range 8).filterMap (sourceCandidateAt d (i + 1))

/-- A parent and its computed sources are all covered by the literal table. -/
def fifthParentCheck (b c d : ℕ) : Bool :=
  let table := beforeSixthList b c
  table.contains d && (fifthSourceList d).all table.contains

theorem fifth_parent_check_sound {b c d : ℕ} (hCheck : fifthParentCheck b c d = true) :
    d ∈ beforeSixthTable b c ∧ nearFifthSourceCandidates d ⊆ beforeSixthTable b c := by
  obtain ⟨hd, hSources⟩ := Bool.and_eq_true_iff.mp hCheck
  refine ⟨List.mem_toFinset.mpr (List.contains_iff_mem.mp hd), ?_⟩
  intro x hx
  exact List.mem_toFinset.mpr
    (List.contains_iff_mem.mp (List.all_eq_true.mp hSources x (List.mem_toFinset.mp hx)))

/-- The total lookup lets a certificate select a block with concrete indices. -/
def fifthParentAt (b c i : ℕ) : ℕ := (beforeFifthList b c)[i]?.getD 0

theorem fifth_parent_at_index (b c : ℕ) (i : Fin (beforeFifthList b c).length) :
    fifthParentAt b c i.val = (beforeFifthList b c).get i := by
  simp only [fifthParentAt, List.getElem?_eq_getElem i.isLt, Option.getD_some, List.get_eq_getElem]

def fifthBlockCheck (b c lo len : ℕ) : Bool :=
  (List.range len).all fun i => fifthParentCheck b c (fifthParentAt b c (lo+i))

theorem fifth_parent_check_in_block {b c lo len i : ℕ}
    (hCheck : fifthBlockCheck b c lo len = true) (hLo : lo ≤ i) (hHi : i < lo + len) :
    fifthParentCheck b c (fifthParentAt b c i) = true := by
  have hIndex : lo + (i - lo) = i := by omega
  have h := List.all_eq_true.mp hCheck (i-lo) (List.mem_range.mpr (by omega))
  simpa only [hIndex] using h

end OMA.Erdos1052Z11NearExactTenSeedFifthCover
