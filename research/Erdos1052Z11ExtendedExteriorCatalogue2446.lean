import Erdos1052Z11ExtendedSuccessorDataCoverage2446
import Erdos1052Z11UniversalExteriorCatalogue2446
import Erdos1052Z11ExtendedSuccessorShape2446
import Erdos1052Z11ExtendedSuccessorChecks2446
import Erdos1052Z11BinaryHalfModEight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExtendedExteriorCatalogue2446

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExtendedSuccessorData2446
  (extendedExteriorLimit2446 extendedCoreProducts2446 extendedFreePrimes2446 extendedExteriorPrimes2446
    extendedTerminalBases2446 extended_terminal_base_of_core2446 extended_terminal_base_of_exterior2446
    extended_terminal_base_of_mixed2446 extended_exterior_of_universal2446)
open OMA.Erdos1052Z11ExtendedSuccessorShape2446 (core45_exterior_successor_extended_base_at_2446)
open OMA.Erdos1052Z11ExtendedSuccessorChecks2446 (extended_successor_covered2446)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11UniversalSuccessorData2446 (exteriorLimit2446)
open OMA.Erdos1052Z11UniversalExteriorCatalogue2446 (core45_exterior_mem_universal_at_2446)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- A bounded base coming from the core or a listed exterior is covered by
one of the three parts of the successor enumeration. -/
theorem extended_base_of_successor_shape2446 {T : Finset ℕ} {r A : ℕ}
    (hABound : A ≤ extendedExteriorLimit2446)
    (hShape : A ∈ extendedCoreProducts2446 ∨ ∃ d ∈ T, d < r ∧
      (A = d ∨ ∃ f ∈ extendedFreePrimes2446, A = d * f))
    (hEarlier : ∀ d ∈ T, d < r → d ≤ extendedExteriorLimit2446 → d ∈ extendedExteriorPrimes2446) :
    A ∈ extendedTerminalBases2446 := by
  rcases hShape with hCore | ⟨d, hdT, hdLt, hD | ⟨f, hf, hDF⟩⟩
  · exact extended_terminal_base_of_core2446 hCore
  · subst A
    exact extended_terminal_base_of_exterior2446 (hEarlier d hdT hdLt hABound)
  · subst A
    have hfPos : 0 < f := by
      have hChecked : (extendedFreePrimes2446.all fun p => decide (0 < p)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hChecked f hf)
    have hdBound := (Nat.le_mul_of_pos_right d hfPos).trans hABound
    exact extended_terminal_base_of_mixed2446 (hEarlier d hdT hdLt hdBound) hf hABound

/-- The common catalogue covers every exterior through the stated cutoff
for either core, independently of the presence of a close prime. -/
theorem core45_exterior_mem_extended_at_2446 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∀ x ∈ T, x ≤ extendedExteriorLimit2446 → x ∈ extendedExteriorPrimes2446 := by
  intro P T x
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hxT hxBound
    by_cases hxOld : x ≤ exteriorLimit2446
    · exact extended_exterior_of_universal2446
        (core45_exterior_mem_universal_at_2446 h hS hm4 he4 hb hCore x hxT hxOld)
    have hxNew : exteriorLimit2446 < x := lt_of_not_ge hxOld
    obtain ⟨hxPrime, hxTwo⟩ := hP x (Finset.mem_sdiff.mp hxT).1
    have hxMod := core45_exterior_mod_three h hS hm4 hb hCore x hxT
    let w := padicValNat 2 (x + 1)
    let q := (x + 1) / 2 ^ w
    have hxPowDvd : 2 ^ w ∣ x + 1 := pow_padicValNat_dvd
    have hxPow : x + 1 = 2 ^ w * q := by
      dsimp only [q]
      rw [Nat.mul_comm, Nat.div_mul_cancel hxPowDvd]
    have hxEven : Even (x + 1) := (hxPrime.odd_of_ne_two hxTwo).add_odd odd_one
    have hw : 1 ≤ w := one_le_padicValNat_of_dvd (by omega) (even_iff_two_dvd.mp hxEven)
    have hTwo : 2 ≤ (2 : ℕ) ^ w := Nat.pow_le_pow_right Nat.zero_lt_two hw
    have hQTwice : 2 * q ≤ x + 1 := (Nat.mul_le_mul_right q hTwo).trans_eq hxPow.symm
    have hQBound : q ≤ extendedExteriorLimit2446 := by omega
    obtain ⟨j, A, _, _, hAQ, hShape, hSupport⟩ :=
      core45_exterior_successor_extended_base_at_2446 h hS hm4 he4 hb hCore hxT hxPow hQBound
    have hA := extended_base_of_successor_shape2446 (hAQ.trans hQBound) hSupport
      (fun d hd hLt hLe => ih d hLt hd hLe)
    refine extended_successor_covered2446 (j := j) (a := w) (p := x) hA hw hxPrime hxNew hxMod hxBound ?_
    rw [hxPow, hShape, Nat.mul_assoc]

#print axioms extended_base_of_successor_shape2446
#print axioms core45_exterior_mem_extended_at_2446

end OMA.Erdos1052Z11ExtendedExteriorCatalogue2446
