import Erdos1052Z11ExteriorCapAfterFourInserts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCapAfterFiveInserts

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorCapAfterFourInserts
  (available_card_insert_le available_card_after_four_inserts_le least_exterior_lt_of_pure_cap)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open private W B from Erdos1052Z11Without240283

/-- Five insertions increase the available-factor count by at most five. -/
theorem available_card_after_five_inserts_le (C : Finset ℕ) (p q r s t : ℕ) :
    (availableCoreFactors (insert t (insert s (insert r (insert q (insert p C)))))).card ≤
      (availableCoreFactors C).card + 5 := calc
  _ ≤ (availableCoreFactors (insert s (insert r (insert q (insert p C))))).card + 1 :=
    available_card_insert_le _ t
  _ ≤ _ := Nat.add_le_add_right (available_card_after_four_inserts_le C p q r s) 1

/-- Apply the abundance cap to the core obtained by inserting five primes. -/
theorem least_exterior_after_five_insert_lt_of_pure_cap {m e m₀ e₀ p q r s t k L : ℕ}
    {P C : Finset ℕ} {U : ℚ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hCore : C ⊆ P) (hpP : p ∈ P) (hqP : q ∈ P) (hrP : r ∈ P) (hsP : s ∈ P) (htP : t ∈ P)
    (hm : m₀ ≤ m) (he : e₀ ≤ e)
    (hCard : (availableCoreFactors C).card + 5 ≤ k) (hL : 3 ≤ L)
    (hPure : ∀ R : Finset ℕ, (∀ x ∈ R, x.Prime ∧ L ≤ x) →
      (∀ x ∈ R, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) → (∏ x ∈ R, B x) ≤ U)
    (hCap : seedRatio m₀ e₀ *
      (∏ x ∈ insert t (insert s (insert r (insert q (insert p C)))), W x) * (B L ^ k * U) < 2) :
    let D := insert t (insert s (insert r (insert q (insert p C))))
    ∃ u ∈ P \ D, u < L ∧ (∀ v ∈ P \ D, u ≤ v) ∧
      (∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ u + 1 → v ∈ D) := by
  have hD := Finset.insert_subset htP (Finset.insert_subset hsP
    (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCore))))
  exact least_exterior_lt_of_pure_cap hP E hD
    ((available_card_after_five_inserts_le C p q r s t).trans hCard) hm he hL hPure hCap

end OMA.Erdos1052Z11ExteriorCapAfterFiveInserts
