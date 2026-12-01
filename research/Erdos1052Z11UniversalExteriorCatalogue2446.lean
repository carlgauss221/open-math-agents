import Erdos1052Z11UniversalSuccessorData2446
import Erdos1052Z11UniversalSuccessorShape2446
import Erdos1052Z11UniversalSuccessorChecks2446
import Erdos1052Z11BinaryHalfModEight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11UniversalExteriorCatalogue2446

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11UniversalSuccessorData2446
  (exteriorLimit2446 universalCoreProducts2446 universalFreePrimes2446 universalExteriorPrimes2446
    universalTerminalBases2446 universal_terminal_base_of_core2446 universal_terminal_base_of_exterior2446
    universal_terminal_base_of_mixed2446)
open OMA.Erdos1052Z11UniversalSuccessorShape2446 (core45_exterior_successor_base_at_2446)
open OMA.Erdos1052Z11UniversalSuccessorChecks2446 (universal_successor_covered2446)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- A bounded base coming from the core or a listed exterior is covered by
one of the three parts of the successor enumeration. -/
theorem universal_base_of_successor_shape2446 {T : Finset ℕ} {r A : ℕ}
    (hABound : A ≤ exteriorLimit2446)
    (hShape : A ∈ universalCoreProducts2446 ∨ ∃ d ∈ T, d < r ∧
      (A = d ∨ ∃ f ∈ universalFreePrimes2446, A = d * f))
    (hEarlier : ∀ d ∈ T, d < r → d ≤ exteriorLimit2446 → d ∈ universalExteriorPrimes2446) :
    A ∈ universalTerminalBases2446 := by
  rcases hShape with hCore | ⟨d, hdT, hdLt, hD | ⟨f, hf, hDF⟩⟩
  · exact universal_terminal_base_of_core2446 hCore
  · subst A
    exact universal_terminal_base_of_exterior2446 (hEarlier d hdT hdLt hABound)
  · subst A
    have hfPos : 0 < f := by
      have hChecked : (universalFreePrimes2446.all fun p => decide (0 < p)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hChecked f hf)
    have hdBound := (Nat.le_mul_of_pos_right d hfPos).trans hABound
    exact universal_terminal_base_of_mixed2446 (hEarlier d hdT hdLt hdBound) hf hABound

/-- The common catalogue covers every exterior through the stated cutoff
for either core, independently of the presence of a close prime. -/
theorem core45_exterior_mem_universal_at_2446 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∀ x ∈ T, x ≤ exteriorLimit2446 → x ∈ universalExteriorPrimes2446 := by
  intro P T x
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hxT hxBound
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
    obtain ⟨hxPrime, hxTwo⟩ := hP x hxP
    obtain ⟨hxFloor, hxClose⟩ := floor_and_cases_of_balance hP E hm4 he4 hb hCP x hxP hxC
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
    have hQBound : q ≤ exteriorLimit2446 := by omega
    obtain ⟨j, A, _, _, hAQ, hShape, hSupport⟩ :=
      core45_exterior_successor_base_at_2446 h hS hm4 he4 hb hCore hxT hxPow hQBound
    have hA := universal_base_of_successor_shape2446 (hAQ.trans hQBound) hSupport
      (fun d hd hLt hLe => ih d hLt hd hLe)
    refine universal_successor_covered2446 (j := j) (a := w) (p := x) hA hw hxPrime hxFloor ?_ hxMod hxBound ?_
    · intro hClose
      simpa [closePrimes] using hxClose hClose
    · rw [hxPow, hShape, Nat.mul_assoc]

#print axioms universal_base_of_successor_shape2446
#print axioms core45_exterior_mem_universal_at_2446

end OMA.Erdos1052Z11UniversalExteriorCatalogue2446
