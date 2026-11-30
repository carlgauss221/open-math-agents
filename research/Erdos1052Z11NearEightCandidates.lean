import Erdos1052Z11NearEightFirstCoreChecks
import Erdos1052Z11NearEightSecondCoreChecks
import Erdos1052Z11NearEightSourceChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open private free from Erdos1052Z11Core45FarSieveData

private theorem checked_core {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    nearEightCoreRowsChecked b c := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact near_eight_first_core_checked hc
  · exact near_eight_second_core_checked hc

theorem near_eight_core_cases {b c x a j : ℕ} {rank : Fin 5} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hx : x.Prime)
    (hLo : nearEightFloor < x) (hHi : x < nearEightLimit rank)
    (hF : F ⊆ insert c (free b)) (hCard : F.card ≤ 2) (ha : 1 ≤ a)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    x ∈ nearEightCoreCandidates b c rank :=
  near_eight_core_of_rows hb hc (checked_core hb hc) hx hLo hHi hF hCard ha hShape

theorem near_eight_source_cases {b c d x a j : ℕ} {rank : Fin 5}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hx : x.Prime)
    (hLo : nearEightFloor < x) (hHi : x < nearEightLimit rank)
    (hd : d ∈ nearEightParents b c rank) (ha : 1 ≤ a)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) :
    (d,x) ∈ nearEightSourcePairs b c rank :=
  near_eight_source_of_rows hb hc (near_eight_source_rows_checked hb hc) hx hLo hHi hd ha hShape

end OMA.Erdos1052Z11NearEightCandidates
