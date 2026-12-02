import Erdos1052Z11ElevenSeedPrime2998
import Erdos1052Z11NoPrimeElevenSeedAtTwenty
import Erdos1052Z11ExcludeEleven3022AtTwenty

namespace OMA.Erdos1052Z11ExcludeEleven2998AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenSeedPrime2998 (normalized_eleven_seed_prime_2998)
open OMA.Erdos1052Z11NoPrimeElevenSeedAtTwenty (core45_eleven_seed_not_prime_at_twenty)
open OMA.Erdos1052Z11ExcludeEleven3022AtTwenty
  (core45_single_large_nonseed_eleven_eq_2998_or_ge_3202_at_twenty)

set_option maxRecDepth 18000
set_option exponentiation.threshold 4000
set_option maxHeartbeats 12000000

/-- The prime normalized seed excludes eleven exponent 2998 in this profile. -/
theorem core45_eleven_exponent_ne_2998_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e ≠ 2998 := by
  intro P T G m e N hCount hG hOne he
  have hNo := core45_eleven_seed_not_prime_at_twenty h hS hm4 he4 hb hCore hCount hG hOne
  change ¬ ((1 + 11 ^ e) / 122).Prime at hNo
  rw [he] at hNo
  exact hNo normalized_eleven_seed_prime_2998

/-- Six large exteriors and one large nonseed among at most twenty
exteriors now require an eleven exponent at least 3202. -/
theorem core45_single_large_nonseed_eleven_ge_3202_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 3202 ≤ e := by
  intro P T G m e N hCount hG hOne
  exact (core45_single_large_nonseed_eleven_eq_2998_or_ge_3202_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne).resolve_left
      (core45_eleven_exponent_ne_2998_at_twenty h hS hm4 he4 hb hCore hCount hG hOne)

#print axioms core45_eleven_exponent_ne_2998_at_twenty
#print axioms core45_single_large_nonseed_eleven_ge_3202_at_twenty

end OMA.Erdos1052Z11ExcludeEleven2998AtTwenty
