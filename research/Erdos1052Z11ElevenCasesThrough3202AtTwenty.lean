import Erdos1052Z11ExcludeEleven2974AtTwenty
import Erdos1052Z11ElevenHalfDivisorChecksThrough1600
import Erdos1052Z11ElevenSeedDivisorModThree

namespace OMA.Erdos1052Z11ElevenCasesThrough3202AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052Z11ExcludeEleven2974AtTwenty
  (core45_single_large_nonseed_eleven_ge_2998_at_twenty)
open OMA.Erdos1052Z11ElevenSeedDivisorModThree (core45_normalized_eleven_seed_divisor_mod_three)
open OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough1600 (eleven_half_has_divisor_through1600)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- For either 45-prime core, the eleven exponents in this interval are
restricted to 2998 and 3022. -/
theorem core45_eleven_eq_2998_or_3022_of_between {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 2998 ≤ n.factorization 11) (heHi : n.factorization 11 < 3202) :
    n.factorization 11 = 2998 ∨ n.factorization 11 = 3022 := by
  let e := n.factorization 11
  change 2998 ≤ e at heLo
  change e < 3202 at heHi
  change e % 4 = 2 at he4
  change e = 2998 ∨ e = 3022
  have hCases := (core45_eleven_half_cases_of_lt_122779 h hS hm4 he4 hb hCore
    (show e < 122779 by omega)).2
  change (e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2 at hCases
  have hPrime : (e / 2).Prime := by
    rcases hCases with hPrime | hSquare | hProduct | hSquare
    · exact hPrime
    · omega
    · omega
    · omega
  have hDouble : 2 * (e / 2) = e := by omega
  rcases eleven_half_has_divisor_through1600 (by omega : 1499 ≤ e / 2)
      (by omega : e / 2 < 1601) hPrime with h2998 | h3022 | ⟨d, hd, hBad, hDvd⟩
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · rw [hDouble] at hDvd
    rcases hBad with hSmall | hResidue
    · exact ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd hSmall).2 hDvd).elim
    · exact (hResidue (core45_normalized_eleven_seed_divisor_mod_three h hS hm4 he4 hb hCore hDvd)).elim

/-- In the twenty-exterior profile with six large exteriors and exactly one
large nonseed, the eleven exponent is 2998, 3022, or at least 3202. -/
theorem core45_eleven_eq_2998_or_3022_or_ge_3202_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e = 2998 ∨ e = 3022 ∨ 3202 ≤ e := by
  intro P T G m e N hCount hG hOne
  have heLo : 2998 ≤ e :=
    core45_single_large_nonseed_eleven_ge_2998_at_twenty h hS hm4 he4 hb hCore hCount hG hOne
  by_cases heHi : e < 3202
  · rcases core45_eleven_eq_2998_or_3022_of_between h hS hm4 he4 hb hCore heLo heHi with h2998 | h3022
    · exact Or.inl h2998
    · exact Or.inr (Or.inl h3022)
  · exact Or.inr (Or.inr (Nat.le_of_not_gt heHi))

#print axioms core45_eleven_eq_2998_or_3022_of_between
#print axioms core45_eleven_eq_2998_or_3022_or_ge_3202_at_twenty

end OMA.Erdos1052Z11ElevenCasesThrough3202AtTwenty
