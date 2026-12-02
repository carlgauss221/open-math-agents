import Erdos1052Z11NineSophie40000WindowFermatPart00
import Erdos1052Z11NineSophie40000WindowFermatPart01
import Erdos1052Z11NineSophie40000WindowFermatPart02
import Erdos1052Z11NineSophie40000WindowFermatPart03
import Erdos1052Z11NineSophie40000WindowFermatPart04
import Erdos1052Z11NineSophie40000WindowFermatPart05
import Erdos1052Z11NineSophie40000WindowFermatPart06
import Erdos1052Z11NineSophie40000WindowFermatPart07
import Erdos1052Z11NineSophie40000WindowFermatPart08
import Erdos1052Z11NineSophie40000WindowFermatPart09
import Erdos1052Z11NineSophie40000WindowFermatPart10
import Erdos1052Z11NineSophie40000WindowFermatPart11
import Erdos1052Z11NineSophie40000WindowFermatPart12
import Erdos1052Z11NineSophie40000WindowFermatPart13
import Erdos1052Z11NineSophie40000WindowFermatPart14
import Erdos1052Z11NineSophie40000WindowFermatPart15
import Erdos1052Z11NineSophie40000WindowRows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophie40000WindowBlockData

open OMA.Erdos1052Z11NineSophieSingletonChainComposites (sophieSingletonChainBlock BlockObstruction ChainRow)
open OMA.Erdos1052Z11NineSophie40000WindowFermat
open private blockCheck obstruction_of_check from Erdos1052Z11NineSophieSingletonChainBlockData

set_option Elab.async false
set_option maxRecDepth 36000
set_option maxHeartbeats 22000000

private theorem window40000_fermat_composite {u : ℕ} {sign : Bool} (h : (u, sign) ∈ window40000FermatKeys) :
    ¬ (sophieSingletonChainBlock sign u).Prime := by
  simp only [window40000FermatKeys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Half40609Minus.composite
  · exact Half42257Plus.composite
  · exact Half42379Minus.composite
  · exact Half42499Minus.composite
  · exact Half43003Minus.composite
  · exact Half44257Plus.composite
  · exact Half46051Minus.composite
  · exact Half47017Minus.composite
  · exact Half48073Plus.composite
  · exact Half48563Minus.composite
  · exact Half49193Plus.composite
  · exact Half50993Plus.composite
  · exact Half52361Plus.composite
  · exact Half52363Minus.composite
  · exact Half52673Minus.composite
  · exact Half53161Plus.composite
  · exact Half54091Minus.composite
  · exact Half54193Plus.composite
  · exact Half54721Minus.composite
  · exact Half54721Plus.composite
  · exact Half55201Plus.composite
  · exact Half55681Plus.composite
  · exact Half56681Plus.composite
  · exact Half56857Plus.composite
  · exact Half57059Minus.composite
  · exact Half57793Plus.composite
  · exact Half57923Minus.composite
  · exact Half58049Minus.composite
  · exact Half59113Minus.composite
  · exact Half59113Plus.composite
  · exact Half59779Minus.composite

/-- Both signs of a checked row have either a compositeness certificate or a
small odd divisor of the successor apart from eleven. -/
theorem window40000_row_obstruction {row : ChainRow} (hr : row ∈ window40000CheckedRows) (sign : Bool) :
    BlockObstruction (sophieSingletonChainBlock sign row.index) := by
  let d := if sign then row.positiveDivisor else row.negativeDivisor
  have h : window40000BlockCheck row.index sign d = true := window40000_row_check hr sign
  by_cases hd : d = 0
  · have hKey : decide ((row.index, sign) ∈ window40000FermatKeys) = true := by
      simpa only [window40000BlockCheck, if_pos hd] using h
    exact Or.inl (window40000_fermat_composite (of_decide_eq_true hKey))
  · have hDvd : blockCheck (sophieSingletonChainBlock sign row.index) d = true := by
      simpa only [window40000BlockCheck, if_neg hd] using h
    exact obstruction_of_check hDvd

/-- Each of the listed indices between 40000 and 59999 has an obstruction for either sign. -/
theorem window40000_block_obstruction {u : ℕ} (hu : u ∈ window40000CheckedRows.map ChainRow.index)
    (sign : Bool) : BlockObstruction (sophieSingletonChainBlock sign u) := by
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hu
  exact window40000_row_obstruction hr sign

#print axioms window40000_block_obstruction

end OMA.Erdos1052Z11NineSophie40000WindowBlockData
