import Erdos1052Z11NearEightCandidateData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightCandidates

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem nearEightLimit_le_fifth (rank : Fin 5) : nearEightLimit rank ≤ nearEightLimit 4 := by
  fin_cases rank <;> decide +kernel

theorem near_eight_parent_mem {b c x : ℕ} {i rank : Fin 5}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hRank : i < rank)
    (hx : x ∈ nearEightCandidates b c i) : x ∈ nearEightParents b c rank := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ i rank : Fin 5, i < rank →
      nearEightCandidates b c i ⊆ nearEightParents b c rank := by decide +kernel
  exact hCheck b hb c hc i rank hRank hx

theorem near_eight_parent_floor {b c d : ℕ} {rank : Fin 5}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hd : d ∈ nearEightParents b c rank) :
    nearEightFloor ≤ d := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ rank : Fin 5,
      ∀ d ∈ nearEightParents b c rank, nearEightFloor ≤ d := by decide +kernel
  exact hCheck b hb c hc rank d hd

theorem near_eight_parent_at_fifth {b c d : ℕ} {rank : Fin 5}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hd : d ∈ nearEightParents b c rank) :
    d ∈ nearEightParents b c 4 := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ rank : Fin 5,
      nearEightParents b c rank ⊆ nearEightParents b c 4 := by decide +kernel
  exact hCheck b hb c hc rank hd

theorem near_eight_core_restrict {b c x : ℕ} {rank : Fin 5}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hx : x ∈ nearEightCoreCandidates b c 4)
    (hHi : x < nearEightLimit rank) : x ∈ nearEightCoreCandidates b c rank := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ rank : Fin 5,
      ∀ x ∈ nearEightCoreCandidates b c 4, x < nearEightLimit rank →
        x ∈ nearEightCoreCandidates b c rank := by decide +kernel
  exact hCheck b hb c hc rank x hx hHi

theorem near_eight_source_restrict {b c d x : ℕ} {rank : Fin 5}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hx : (d,x) ∈ nearEightSourcePairs b c 4)
    (hd : d ∈ nearEightParents b c rank) (hHi : x < nearEightLimit rank) :
    (d,x) ∈ nearEightSourcePairs b c rank := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ rank : Fin 5,
      ∀ dx ∈ nearEightSourcePairs b c 4, dx.1 ∈ nearEightParents b c rank →
        dx.2 < nearEightLimit rank → dx ∈ nearEightSourcePairs b c rank := by decide +kernel
  exact hCheck b hb c hc rank (d,x) hx hd hHi

end OMA.Erdos1052Z11NearEightCandidates
