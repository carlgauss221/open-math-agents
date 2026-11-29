import Erdos1052Z11CompatibleDivisorsAfter7496191
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DivisorsAt10307263

open scoped BigOperators
open OMA.Erdos1052Z11NextUpperAfter7496191 (coreWith749)
open private W from Erdos1052Z11Without240283
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 16384

def coreWith103 : Finset ℕ := insert 10307263 coreWith749

def coreWith461 : Finset ℕ := insert 46137211 coreWith103

def coreWith922 : Finset ℕ := insert 92274421 coreWith461

/-- The fixed primes with 10307263 and 46137211 leave room only for
further prime divisors at least 90193351. -/
theorem further_ge_of_46137211 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : coreWith461 ⊆ P) :
    ∀ p ∈ P, p ∉ coreWith461 → 90193351 ≤ p := by
  intro p hp hout
  exact lower_bound_of_extension hP E hC (by decide +kernel) hp hout

/-- The next two candidates below the lower bound cannot coexist with 46137211. -/
theorem excludes_of_46137211 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : coreWith461 ⊆ P) :
    77948683 ∉ P ∧ 87093247 ∉ P :=
  ⟨fun hp => (by decide : ¬ 90193351 ≤ 77948683)
      (further_ge_of_46137211 hP E hC _ hp (by decide)),
    fun hp => (by decide : ¬ 90193351 ≤ 87093247)
      (further_ge_of_46137211 hP E hC _ hp (by decide))⟩

/-- If the first source of 46137211 is 92274421, every remaining
simple prime is at least 3999162979. -/
theorem further_ge_of_92274421 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : coreWith922 ⊆ P) :
    ∀ p ∈ P, p ∉ coreWith922 → 3999162979 ≤ p := by
  intro p hp hout
  exact lower_bound_of_extension hP E hC (by decide +kernel) hp hout

/-- If 119002003 supplies 2704591 alongside 46137211, every
other additional simple prime is at least 372568261. -/
theorem further_ge_of_119002003 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : coreWith461 ⊆ P) (h119 : 119002003 ∈ P) :
    ∀ p ∈ P, p ∉ insert 119002003 coreWith461 → 372568261 ≤ p := by
  intro p hp hout
  exact lower_bound_of_extension hP E (Finset.insert_subset h119 hC) (by decide +kernel) hp hout

end OMA.Erdos1052Z11DivisorsAt10307263
