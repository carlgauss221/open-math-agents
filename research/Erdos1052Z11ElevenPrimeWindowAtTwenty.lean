import Erdos1052Z11SingleNonseedElevenUpperAtTwenty
import Erdos1052Z11ElevenExponentAtLeast5000AtTwenty
import Erdos1052Z11FarEighteenElevenHalfCases

namespace OMA.Erdos1052Z11ElevenPrimeWindowAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenExponentAtLeast5000AtTwenty (core45_single_large_nonseed_eleven_ge_5000_at_twenty)
open OMA.Erdos1052Z11SingleNonseedElevenUpperAtTwenty (core45_single_large_nonseed_eleven_le_13738_at_twenty)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The prime half-indices in the bounded eleven-exponent interval. -/
def elevenHalfCandidatesAtTwenty : List ℕ :=
  (List.range' 2500 4370).filter (fun s => decide s.Prime)

/-- The eleven exponent is twice a prime from a finite interval in this profile. -/
theorem core45_single_large_nonseed_eleven_prime_window_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      5000 ≤ e ∧ e ≤ 13738 ∧ e / 2 ∈ elevenHalfCandidatesAtTwenty := by
  intro P T G m e N hCount hG hOne
  have hLo : 5000 ≤ e := core45_single_large_nonseed_eleven_ge_5000_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have hHi : e ≤ 13738 := core45_single_large_nonseed_eleven_le_13738_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have hHalf := (core45_eleven_half_cases_of_lt_122779 h hS hm4 he4 hb hCore
    (show e < 122779 by omega)).2
  change (e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2 at hHalf
  have hPrime : (e / 2).Prime := by
    rcases hHalf with hp | hp | hp | hp
    · exact hp
    · omega
    · omega
    · omega
  refine ⟨hLo, hHi, ?_⟩
  change e / 2 ∈ (List.range' 2500 4370).filter (fun s => decide s.Prime)
  exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, decide_eq_true hPrime⟩

#print axioms core45_single_large_nonseed_eleven_prime_window_at_twenty

end OMA.Erdos1052Z11ElevenPrimeWindowAtTwenty
