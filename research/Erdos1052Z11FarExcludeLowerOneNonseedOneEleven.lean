import Erdos1052Z11FarLowerOneNonseedOneEleven
import Erdos1052Z11FarOneElevenResidueChecks

namespace OMA.Erdos1052Z11FarExcludeLowerOneNonseedOneEleven

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLowerOneNonseedOneEleven (core45_far_exclude_one_nonseed_one_eleven_of_gap)
open OMA.Erdos1052Z11FarOneElevenResidueChecks (core45_far_one_eleven_residue_gap)

/-- With a single large eleven seed divisor, a far profile cannot have exactly
one large exterior outside both seeds. -/
theorem core45_far_exclude_one_nonseed_one_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → E.card = 1 → N.card ≠ 1 := by
  intro P T G m e E N hCount hE
  exact core45_far_exclude_one_nonseed_one_eleven_of_gap h hS hm4 he4 hb hCore hAbsent hCount hE
    (core45_far_one_eleven_residue_gap h hS hm4 he4 hb hCore)

#print axioms core45_far_exclude_one_nonseed_one_eleven

end OMA.Erdos1052Z11FarExcludeLowerOneNonseedOneEleven
