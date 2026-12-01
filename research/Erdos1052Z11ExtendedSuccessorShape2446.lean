import Erdos1052Z11UniversalSuccessorShape2446
import Erdos1052Z11ExtendedSuccessorData2446
import Erdos1052Z11ExtendedSuccessorDataCoverage2446

namespace OMA.Erdos1052Z11ExtendedSuccessorShape2446

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11UniversalSuccessorShape2446 (core45_exterior_successor_base_of_odd_part_lt)
open OMA.Erdos1052Z11ExtendedSuccessorData2446

/-- The larger odd-part cutoff requires the extended products and allows
eleven exponents through 34. -/
theorem core45_exterior_successor_extended_base_at_2446 {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q ≤ extendedExteriorLimit2446 →
      ∃ j A : ℕ, 1 ≤ padicValNat 2 (r + 1) ∧ j ≤ 34 ∧ A ≤ q ∧ q = 11 ^ j * A ∧
        (A ∈ extendedCoreProducts2446 ∨
          ∃ d ∈ T, d < r ∧ (A = d ∨ ∃ f ∈ extendedFreePrimes2446, A = d * f)) := by
  intro P T hr hPow hQ
  have hSmall := hQ.trans_lt (by decide +kernel : extendedExteriorLimit2446 < (907039141 : ℕ) ^ 4)
  obtain ⟨j, A, hw, hAPos, hALe, hqShape, hCase⟩ :=
    core45_exterior_successor_base_of_odd_part_lt h hS hm4 he4 hb hCore hr hPow hSmall
  have hj : j ≤ 34 := by
    apply Nat.le_of_lt_succ
    refine (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp ?_
    exact ((Nat.le_mul_of_pos_right _ hAPos).trans_eq hqShape.symm).trans_lt
      (hQ.trans_lt (by decide +kernel))
  refine ⟨j, A, hw, hj, hALe, hqShape, ?_⟩
  rcases hCase with ⟨F, hF, hCard, rfl⟩ | ⟨d, hd, hdLt, hPart⟩
  · exact Or.inl (extended_core_product_mem2446 hb hF hCard (hALe.trans hQ))
  · refine Or.inr ⟨d, hd, hdLt, ?_⟩
    rcases hPart with hdEq | ⟨f, hf, hfEq⟩
    · exact Or.inl hdEq
    · exact Or.inr ⟨f, extended_free_mem2446 hb hf, hfEq⟩

#print axioms core45_exterior_successor_extended_base_at_2446

end OMA.Erdos1052Z11ExtendedSuccessorShape2446
