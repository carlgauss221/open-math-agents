import Erdos1052Z11Core45NearShortElevenLinkPairs
import Erdos1052Z11BinaryHalf3041Obstruction

namespace OMA.Erdos1052Z11Core45NearShortElevenTwelvePairs

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45NearShortElevenLinkPairs
  (nearShortElevenLinkPairs core45_near_short_eleven_link_pairs)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)

/-- The close pairs after the Proth-prime obstruction at half-index 3041. -/
def nearShortElevenTwelvePairs : List (ℕ × ℕ) :=
  [(838,2657),(838,2659),(842,2657),(842,2659),
   (898,2657),(898,2659),(898,2897),(898,2971),
   (914,2657),(914,2659),(914,2897),(914,2971)]

private theorem checked_pairs :
    nearShortElevenLinkPairs.filter (fun row => decide (row.2 ≠ 3041)) = nearShortElevenTwelvePairs := by
  decide +kernel

/-- The short eleven window in the close profiles leaves twelve pairs. -/
theorem core45_near_short_eleven_twelve_pairs {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let s := padicValNat 2 n / 2
    T.card ≤ 20 → G.card = 6 → e < 1138 → (e, s) ∈ nearShortElevenTwelvePairs := by
  intro P T G e s hCount hG heHi
  have hPairs := core45_near_short_eleven_link_pairs h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  have hNe := core45_binary_half_ne_3041 h hS hm4 he4 hb hCore
  rw [← checked_pairs]
  exact List.mem_filter.mpr ⟨hPairs, decide_eq_true hNe⟩

#print axioms core45_near_short_eleven_twelve_pairs

end OMA.Erdos1052Z11Core45NearShortElevenTwelvePairs
