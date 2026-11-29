import Erdos1052Z11SieveAfter10307263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompatibilityAfter10307263

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11SieveAfter10307263 (candidates)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W from Erdos1052Z11Without240283
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16384

def coreWithTwo : Finset ℕ := insert 87093247 (insert 77948683 coreWith103)

def coreWithThree : Finset ℕ := insert 119002003 coreWithTwo

/-- The first two small alternatives leave room only for further simple primes
at least 118331000. -/
theorem further_ge_of_two {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreWithTwo ⊆ P) :
    ∀ p ∈ P, p ∉ coreWithTwo → 118331000 ≤ p := by
  intro p hp hout
  exact lower_bound_of_extension hP E hC (by decide +kernel) hp hout

/-- With all three small alternatives present, every remaining simple prime
is at least 20985925723. -/
theorem further_ge_of_three {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreWithThree ⊆ P) :
    ∀ p ∈ P, p ∉ coreWithThree → 20985925723 ≤ p := by
  intro p hp hout
  exact lower_bound_of_extension hP E hC (by decide +kernel) hp hout

/-- The first three alternatives exclude every other candidate in the finite sieve. -/
theorem excludes_other_candidates_of_three {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreWithThree ⊆ P) :
    ∀ p ∈ candidates, p ∉ coreWithThree → p ∉ P := by
  intro p hc hout hp
  have hSmall : ∀ q ∈ candidates, q < 20985925723 := by decide
  exact (not_le_of_gt (hSmall p hc)) (further_ge_of_three hP E hC p hp hout)

/-- Both successors are divisible by 1933, so the two primes are incompatible. -/
theorem excludes_348372991_of_87093247 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h87 : 87093247 ∈ P) : 348372991 ∉ P := by
  intro h348
  have unique := (facts hP (supported_eleven (e := e)) E).2.2.1
  exact (by decide : 87093247 ≠ 348372991)
    (unique 1933 (by decide) (by decide) (by decide) 87093247 h87 348372991 h348 (by decide) (by decide))

/-- Adjoining the small surviving source of 87093247 raises the remaining cutoff. -/
theorem further_ge_with_source21076565773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreWithThree ⊆ P) (hSource : 21076565773 ∈ P) :
    ∀ p ∈ P, p ∉ insert 21076565773 coreWithThree → 4879865363174 ≤ p := by
  intro p hp hout
  exact lower_bound_of_extension hP E (Finset.insert_subset hSource hC) (by decide +kernel) hp hout

end OMA.Erdos1052Z11CompatibilityAfter10307263
