import Erdos1052Z11FarOneNonseedSophiePrefix
import Erdos1052Z11FarOneNonseedSophieResidues

namespace OMA.Erdos1052Z11FarExcludeOneLargeNonseed

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarMiddleBinaryCatalog (core45_far_binary_half_mem_at_26530)
open OMA.Erdos1052Z11FarOneNonseedSophiePrefix (core45_far_one_nonseed_sophie_shift)
open OMA.Erdos1052Z11FarOneNonseedSophieResidues (far_sophie_partner_shift_not_dvd)

/-- The far profiles at the middle binary scale cannot have exactly one large
exterior prime outside the two seeds. -/
theorem core45_far_large_nonseed_card_ne_one_of_26530_le {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → N.card ≠ 1 := by
  intro P T G m e N hCount hm hN
  have hs := (core45_far_binary_half_mem_at_26530 h hS hm4 he4 hb hCore hAbsent hCount hm).2
  obtain ⟨F, d, hSign, hdPos, hdCap, hDvd⟩ :=
    core45_far_one_nonseed_sophie_shift h hS hm4 he4 hb hCore hAbsent hCount hm hN
  exact (far_sophie_partner_shift_not_dvd hs hSign hdPos hdCap) hDvd

#print axioms core45_far_large_nonseed_card_ne_one_of_26530_le

end OMA.Erdos1052Z11FarExcludeOneLargeNonseed
