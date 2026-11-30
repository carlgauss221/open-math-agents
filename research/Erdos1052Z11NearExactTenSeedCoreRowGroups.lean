import Erdos1052Z11NearExactTenSeedCoreMultiplierData
import Erdos1052Z11NearExactTenSeedCoreData
import Erdos1052Z11NearExactTenSeedCoreTreeRows

namespace OMA.Erdos1052Z11NearExactTenSeedCore

def seedCoreRowsAt (b c d : ℕ) : Bool :=
  (List.range 28).all fun j => (nearSeedCoreTree b c).rowOK coreFloor coreUpper 97 d j

def seedCoreRowGroup (b c start count : ℕ) : Bool :=
  (((seedCoreMultiplierList b c).drop start).take count).all (seedCoreRowsAt b c)

/-- Retrieve the certificate for one multiplier in a checked group. -/
theorem seed_core_rows_at_of_group {b c start count i : ℕ}
    (hGroup : seedCoreRowGroup b c start count = true)
    (hi : i < (seedCoreMultiplierList b c).length)
    (hLo : start ≤ i) (hHi : i < start + count) :
    seedCoreRowsAt b c (seedCoreMultiplierList b c)[i] = true := by
  apply List.all_eq_true.mp hGroup
  apply List.mem_iff_getElem.mpr
  have hIndex : i - start < (((seedCoreMultiplierList b c).drop start).take count).length := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨i - start, hIndex, ?_⟩
  simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hLo]

end OMA.Erdos1052Z11NearExactTenSeedCore
