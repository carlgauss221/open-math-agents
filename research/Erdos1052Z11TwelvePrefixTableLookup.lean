import Erdos1052Z11TwelvePrefixTablesData

namespace OMA.Erdos1052Z11TwelvePrefixTables

open OMA.Erdos1052Z11TenPrefixTables (Block keys)

/-- Test a key by scanning the entries of the blocks whose endpoints enclose it. -/
def hasTableKey (blocks : List Block) (x d : ℕ) : Bool :=
  blocks.any fun block =>
    decide (block.lower ≤ x ∧ x ≤ block.upper) &&
      block.entries.any (fun e => decide (e.value = x ∧ e.source = d))

theorem mem_keys_of_hasTableKey {blocks : List Block} {x d : ℕ}
    (h : hasTableKey blocks x d = true) : (x, d) ∈ keys blocks := by
  unfold hasTableKey at h
  obtain ⟨block, hBlock, hHit⟩ := List.any_eq_true.mp h
  obtain ⟨e, he, hValues⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hHit).2
  have hEq : e.value = x ∧ e.source = d := of_decide_eq_true hValues
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨e, List.mem_flatMap.mpr ⟨block, hBlock, he⟩, Prod.ext hEq.1 hEq.2⟩)

end OMA.Erdos1052Z11TwelvePrefixTables
