import Erdos1052Z11NineSophieMidWindowFermatPart00
import Erdos1052Z11NineSophieMidWindowFermatPart01
import Erdos1052Z11NineSophieMidWindowFermatPart02
import Erdos1052Z11NineSophieMidWindowFermatPart03
import Erdos1052Z11NineSophieMidWindowFermatPart04
import Erdos1052Z11NineSophieMidWindowFermatPart05
import Erdos1052Z11NineSophieMidWindowFermatPart06
import Erdos1052Z11NineSophieMidWindowFermatPart07
import Erdos1052Z11NineSophieMidWindowFermatPart08
import Erdos1052Z11NineSophieMidWindowFermatPart09
import Erdos1052Z11NineSophieMidWindowFermatPart10
import Erdos1052Z11NineSophieMidWindowFermatPart11
import Erdos1052Z11NineSophieMidWindowFermatPart12
import Erdos1052Z11NineSophieMidWindowFermatPart13
import Erdos1052Z11NineSophieMidWindowRows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieMidWindowBlockData

open OMA.Erdos1052Z11NineSophieSingletonChainComposites (sophieSingletonChainBlock BlockObstruction ChainRow)
open OMA.Erdos1052Z11NineSophieMidWindowFermat
open private blockCheck obstruction_of_check from Erdos1052Z11NineSophieSingletonChainBlockData

set_option Elab.async false
set_option maxRecDepth 36000
set_option maxHeartbeats 22000000

private theorem mid_fermat_composite {u : ℕ} {sign : Bool} (h : (u, sign) ∈ midFermatKeys) :
    ¬ (sophieSingletonChainBlock sign u).Prime := by
  simp only [midFermatKeys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Half20089Minus.composite
  · exact Half20563Minus.composite
  · exact Half20809Minus.composite
  · exact Half21577Plus.composite
  · exact Half21601Minus.composite
  · exact Half21713Plus.composite
  · exact Half21817Plus.composite
  · exact Half21841Plus.composite
  · exact Half22291Minus.composite
  · exact Half22643Minus.composite
  · exact Half23297Plus.composite
  · exact Half24049Minus.composite
  · exact Half25097Plus.composite
  · exact Half25793Plus.composite
  · exact Half25873Plus.composite
  · exact Half26041Plus.composite
  · exact Half26177Minus.composite
  · exact Half27017Plus.composite
  · exact Half29179Minus.composite
  · exact Half30859Minus.composite
  · exact Half31321Plus.composite
  · exact Half31337Plus.composite
  · exact Half31393Minus.composite
  · exact Half31393Plus.composite
  · exact Half31721Plus.composite
  · exact Half32561Plus.composite
  · exact Half32713Plus.composite
  · exact Half32843Minus.composite
  · exact Half33161Plus.composite
  · exact Half34171Minus.composite
  · exact Half34819Minus.composite
  · exact Half34939Minus.composite
  · exact Half35603Minus.composite
  · exact Half36217Minus.composite
  · exact Half36353Minus.composite
  · exact Half37619Minus.composite
  · exact Half37993Plus.composite
  · exact Half38737Minus.composite
  · exact Half38737Plus.composite
  · exact Half38953Minus.composite
  · exact Half39241Plus.composite

/-- Both signs of a checked row have either a compositeness certificate or a
small odd divisor of the successor apart from eleven. -/
theorem mid_window_row_obstruction {row : ChainRow} (hr : row ∈ midCheckedRows) (sign : Bool) :
    BlockObstruction (sophieSingletonChainBlock sign row.index) := by
  let d := if sign then row.positiveDivisor else row.negativeDivisor
  have h : midBlockCheck row.index sign d = true := mid_window_row_check hr sign
  by_cases hd : d = 0
  · have hKey : decide ((row.index, sign) ∈ midFermatKeys) = true := by
      simpa only [midBlockCheck, if_pos hd] using h
    exact Or.inl (mid_fermat_composite (of_decide_eq_true hKey))
  · have hDvd : blockCheck (sophieSingletonChainBlock sign row.index) d = true := by
      simpa only [midBlockCheck, if_neg hd] using h
    exact obstruction_of_check hDvd

/-- Each of the listed middle-window indices has an obstruction for either sign. -/
theorem mid_window_block_obstruction {u : ℕ} (hu : u ∈ midCheckedRows.map ChainRow.index)
    (sign : Bool) : BlockObstruction (sophieSingletonChainBlock sign u) := by
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hu
  exact mid_window_row_obstruction hr sign

#print axioms mid_window_block_obstruction

end OMA.Erdos1052Z11NineSophieMidWindowBlockData
