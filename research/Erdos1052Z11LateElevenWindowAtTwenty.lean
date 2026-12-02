import Erdos1052Z11ElevenExponentAtLeast3566AtTwenty
import Erdos1052Z11ElevenCasesBetween3566And3800
import Erdos1052Z11BinaryCasesAfter3566
import Erdos1052Z11ExcludeBinary7522AtTwenty

namespace OMA.Erdos1052Z11LateElevenWindowAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenExponentAtLeast3566AtTwenty (core45_single_large_nonseed_eleven_ge_3566_at_twenty)
open OMA.Erdos1052Z11ElevenCasesBetween3566And3800 (core45_eleven_exponent_cases_between_3566_3800)
open OMA.Erdos1052Z11BinaryCasesAfter3566 (core45_binary_cases_of_late_eleven_at_twenty)
open OMA.Erdos1052Z11ExcludeBinary7522AtTwenty (core45_binary_exponent_ne_7522_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- Below 3800, the three eleven cases all have one of the two smaller binary exponents. -/
theorem core45_exponents_in_late_window_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e < 3800 →
      e ∈ ([3722, 3746, 3778] : List ℕ) ∧ (m = 5314 ∨ m = 5318) := by
  intro P T G m e N hCount hG hOne heHi
  have heLo := core45_single_large_nonseed_eleven_ge_3566_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have he := core45_eleven_exponent_cases_between_3566_3800
    h hS hm4 he4 hb hCore heLo heHi
  have heCases : e = 3722 ∨ e = 3746 ∨ e = 3778 := by
    change e ∈ ([3722, 3746, 3778] : List ℕ) at he
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using he
  have hm := (core45_binary_cases_of_late_eleven_at_twenty
    h hS hm4 he4 hb hCore heCases hCount hG hOne).1
  have hExcluded := core45_binary_exponent_ne_7522_at_twenty
    h hS hm4 he4 hb hCore he hCount hG hOne
  exact ⟨he, by omega⟩

/-- The profile now has eleven exponent at least 3722. -/
theorem core45_single_large_nonseed_eleven_ge_3722_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 3722 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  have hCase := (core45_exponents_in_late_window_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne (by omega)).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hCase
  omega

#print axioms core45_exponents_in_late_window_at_twenty
#print axioms core45_single_large_nonseed_eleven_ge_3722_at_twenty

end OMA.Erdos1052Z11LateElevenWindowAtTwenty
