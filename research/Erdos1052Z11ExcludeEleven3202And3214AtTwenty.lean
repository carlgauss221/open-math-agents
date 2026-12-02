import Erdos1052Z11RefinedTerminalCofactorAtTwenty
import Erdos1052Z11DividedLatticeRows3202
import Erdos1052Z11DividedLatticeRows3214
import Erdos1052Z11ElevenCasesBetween3202And3566
import Erdos1052Z11ExcludeEleven2998AtTwenty

namespace OMA.Erdos1052Z11ExcludeEleven3202And3214AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11RefinedTerminalCofactorAtTwenty
  (RefinedTerminalRowsCover core45_refined_terminal_cofactor_contradiction)
open OMA.Erdos1052Z11DividedLatticeRows3202 (divided_terminal_row_covered3202)
open OMA.Erdos1052Z11DividedLatticeRows3214 (divided_terminal_row_covered3214)
open OMA.Erdos1052Z11ElevenCasesBetween3202And3566 (core45_eleven_exponent_cases_between_3202_3566)
open OMA.Erdos1052Z11ExcludeEleven2998AtTwenty
  (core45_single_large_nonseed_eleven_ge_3202_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The refined cofactor certificates exclude both exponents directly on n. -/
theorem core45_eleven_exponents_ne_3202_and_3214_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e ≠ 3202 ∧ e ≠ 3214 := by
  intro P T G m e N hCount hG hOne
  have heContradiction (he : e = 3202 ∨ e = 3214) : False := by
    have hCoverage : RefinedTerminalRowsCover e := by
      rcases he with h3202 | h3214
      · rw [h3202]
        exact @divided_terminal_row_covered3202
      · rw [h3214]
        exact @divided_terminal_row_covered3214
    exact core45_refined_terminal_cofactor_contradiction h hS hm4 he4 hb hCore
      he hCoverage hCount hG hOne
  exact ⟨fun h3202 => heContradiction (Or.inl h3202), fun h3214 => heContradiction (Or.inr h3214)⟩

/-- The five remaining exponents below 3566 in the twenty-exterior profile. -/
theorem core45_five_eleven_exponents_below_3566_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e < 3566 →
      e ∈ ([3242, 3338, 3398, 3466, 3494] : List ℕ) := by
  intro P T G m e N hCount hG hOne heHi
  have heLo := core45_single_large_nonseed_eleven_ge_3202_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have hWindow := core45_eleven_exponent_cases_between_3202_3566
    h hS hm4 he4 hb hCore heLo heHi
  obtain ⟨h3202, h3214⟩ := core45_eleven_exponents_ne_3202_and_3214_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  change e ∈ ([3202, 3214, 3242, 3338, 3398, 3466, 3494] : List ℕ) at hWindow
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hWindow ⊢
  omega

/-- The eleven exponent is at least 3242 in both cores for this profile. -/
theorem core45_single_large_nonseed_eleven_ge_3242_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 3242 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heLo
  have hCases := core45_five_eleven_exponents_below_3566_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne (by omega)
  change e ∈ ([3242, 3338, 3398, 3466, 3494] : List ℕ) at hCases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases
  omega

#print axioms core45_eleven_exponents_ne_3202_and_3214_at_twenty
#print axioms core45_five_eleven_exponents_below_3566_at_twenty
#print axioms core45_single_large_nonseed_eleven_ge_3242_at_twenty

end OMA.Erdos1052Z11ExcludeEleven3202And3214AtTwenty
