import Erdos1052Z11NineThreeElevenMiddleRows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeElevenMiddleRows

open OMA.Erdos1052Z11NineSophieSingletonChainComposites (sophieSingletonChainBlock BlockObstruction)
open private blockCheck obstruction_of_check from Erdos1052Z11NineSophieSingletonChainBlockData

set_option Elab.async false
set_option maxRecDepth 85000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 20000

private theorem fermat_5939 : BlockObstruction (sophieSingletonChainBlock false 5939) :=
  obstruction_of_check (d := 0) (by decide +kernel)

private theorem fermat_6163 : BlockObstruction (sophieSingletonChainBlock false 6163) :=
  obstruction_of_check (d := 0) (by decide +kernel)

private theorem fermat_7219 : BlockObstruction (sophieSingletonChainBlock false 7219) :=
  obstruction_of_check (d := 0) (by decide +kernel)

private theorem fermat_7499 : BlockObstruction (sophieSingletonChainBlock false 7499) :=
  obstruction_of_check (d := 0) (by decide +kernel)

private theorem fermat_8929 : BlockObstruction (sophieSingletonChainBlock false 8929) :=
  obstruction_of_check (d := 0) (by decide +kernel)

private theorem fermat_9473 : BlockObstruction (sophieSingletonChainBlock false 9473) :=
  obstruction_of_check (d := 0) (by decide +kernel)

private theorem fermat_key_obstruction {u : ℕ} {sign : Bool}
    (h : (u, sign) ∈ middleSophieFermatKeys) : BlockObstruction (sophieSingletonChainBlock sign u) := by
  simp only [middleSophieFermatKeys, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fermat_5939
  · exact fermat_6163
  · exact fermat_7219
  · exact fermat_7499
  · exact fermat_8929
  · exact fermat_9473

/-- Each sign in the middle band is composite or its successor has a forbidden divisor. -/
theorem middle_sophie_block_obstruction_of_mem {u : ℕ} (h : u ∈ middleSophieIndices) (sign : Bool) :
    BlockObstruction (sophieSingletonChainBlock sign u) := by
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp h
  let d := if sign then row.positiveDivisor else row.negativeDivisor
  have hCheck : middleSophieBlockCheck row.index sign d = true := middle_sophie_row_check hRow sign
  unfold middleSophieBlockCheck at hCheck
  by_cases hd : d = 0
  · rw [if_pos hd] at hCheck
    exact fermat_key_obstruction (of_decide_eq_true hCheck)
  · rw [if_neg hd] at hCheck
    exact obstruction_of_check hCheck

#print axioms middle_sophie_block_obstruction_of_mem

end OMA.Erdos1052Z11NineThreeElevenMiddleRows
