import Erdos1052Z11NearSixCandidateData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixCandidates

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearSixPrefixArithmetic (fourthLimit)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem nearSixLimit_le_fourth (rank : Fin 4) : nearSixLimit rank ≤ fourthLimit := by
  fin_cases rank <;> decide +kernel

theorem near_six_parent_mem {b c x : ℕ} {i rank : Fin 4}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hRank : i < rank)
    (hx : x ∈ nearSixCandidates b c i) : x ∈ nearSixParents b c rank := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ i rank : Fin 4, i < rank →
      nearSixCandidates b c i ⊆ nearSixParents b c rank := by decide +kernel
  exact hCheck b hb c hc i rank hRank hx

theorem near_six_parent_floor {b c d : ℕ} {rank : Fin 4}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hd : d ∈ nearSixParents b c rank) :
    nearSixFloor ≤ d := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ rank : Fin 4,
      ∀ d ∈ nearSixParents b c rank, nearSixFloor ≤ d := by decide +kernel
  exact hCheck b hb c hc rank d hd

theorem near_six_parent_at_fourth {b c d : ℕ} {rank : Fin 4}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hd : d ∈ nearSixParents b c rank) :
    d ∈ nearSixParents b c 3 := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ rank : Fin 4,
      nearSixParents b c rank ⊆ nearSixParents b c 3 := by decide +kernel
  exact hCheck b hb c hc rank hd

theorem near_six_core_restrict {b c x : ℕ} {rank : Fin 4}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hx : x ∈ nearSixCoreCandidates b c 3)
    (hHi : x < nearSixLimit rank) : x ∈ nearSixCoreCandidates b c rank := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ rank : Fin 4,
      ∀ x ∈ nearSixCoreCandidates b c 3, x < nearSixLimit rank →
        x ∈ nearSixCoreCandidates b c rank := by decide +kernel
  exact hCheck b hb c hc rank x hx hHi

theorem near_six_source_restrict {b c d x : ℕ} {rank : Fin 4}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hx : (d,x) ∈ nearSixSourcePairs b c 3)
    (hd : d ∈ nearSixParents b c rank) (hHi : x < nearSixLimit rank) :
    (d,x) ∈ nearSixSourcePairs b c rank := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ rank : Fin 4,
      ∀ dx ∈ nearSixSourcePairs b c 3, dx.1 ∈ nearSixParents b c rank →
        dx.2 < nearSixLimit rank → dx ∈ nearSixSourcePairs b c rank := by decide +kernel
  exact hCheck b hb c hc rank (d,x) hx hd hHi

end OMA.Erdos1052Z11NearSixCandidates
