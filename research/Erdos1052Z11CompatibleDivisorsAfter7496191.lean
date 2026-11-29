import Erdos1052Z11NextUpperAfter7496191
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompatibleDivisorsAfter7496191

open scoped BigOperators
open OMA.Erdos1052Z11NextUpperAfter7496191 (coreWith749)
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 16384

/-- After adjoining 10307263, every remaining simple prime is at least 30523381. -/
theorem further_prime_ge_of_10307263 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreWith749 ⊆ P) (h10307263 : 10307263 ∈ P) :
    ∀ p ∈ P, p ∉ insert 10307263 coreWith749 → 30523381 ≤ p := by
  intro p hp hout
  exact lower_bound_of_extension hP E (Finset.insert_subset h10307263 hC)
    (N := 30523381) (by decide +kernel) hp hout

/-- 10307263 excludes both of the other two small alternatives. -/
theorem excludes_alternatives_of_10307263 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreWith749 ⊆ P) (h10307263 : 10307263 ∈ P) :
    29212543 ∉ P ∧ 29938303 ∉ P := by
  have hBound := further_prime_ge_of_10307263 hP E hC h10307263
  exact ⟨fun h => (by decide +kernel : ¬ 30523381 ≤ 29212543) (hBound _ h (by decide +kernel)),
    fun h => (by decide +kernel : ¬ 30523381 ≤ 29938303) (hBound _ h (by decide +kernel))⟩

end OMA.Erdos1052Z11CompatibleDivisorsAfter7496191
