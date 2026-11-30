import Erdos1052Z11ExteriorCapAfterSevenInserts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCapAfterEightInserts

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorCapAfterFourInserts (available_card_insert_le least_exterior_lt_of_pure_cap)
open OMA.Erdos1052Z11ExteriorCapAfterSevenInserts (available_card_after_seven_inserts_le)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open private W B from Erdos1052Z11Without240283

/-- Eight insertions increase the available-factor count by at most eight. -/
theorem available_card_after_eight_inserts_le (C : Finset ℕ) (p q r s t u v w : ℕ) :
    (availableCoreFactors
      (insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))))).card ≤
      (availableCoreFactors C).card + 8 := calc
  _ ≤ (availableCoreFactors
    (insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))))).card + 1 :=
    available_card_insert_le _ w
  _ ≤ _ := Nat.add_le_add_right (available_card_after_seven_inserts_le C p q r s t u v) 1

/-- Apply an abundance cap after inserting the first eight exterior primes. -/
theorem least_exterior_after_eight_insert_lt_of_pure_cap {m e m₀ e₀ p q r s t u v w k L : ℕ}
    {P C : Finset ℕ} {U : ℚ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hCore : C ⊆ P) (hpP : p ∈ P) (hqP : q ∈ P) (hrP : r ∈ P)
    (hsP : s ∈ P) (htP : t ∈ P) (huP : u ∈ P) (hvP : v ∈ P) (hwP : w ∈ P)
    (hm : m₀ ≤ m) (he : e₀ ≤ e)
    (hCard : (availableCoreFactors C).card + 8 ≤ k) (hL : 3 ≤ L)
    (hPure : ∀ R : Finset ℕ, (∀ x ∈ R, x.Prime ∧ L ≤ x) →
      (∀ x ∈ R, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) → (∏ x ∈ R, B x) ≤ U)
    (hCap : seedRatio m₀ e₀ *
      (∏ x ∈ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))), W x) *
      (B L ^ k * U) < 2) :
    let D := insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))))
    ∃ x ∈ P \ D, x < L ∧ (∀ y ∈ P \ D, x ≤ y) ∧
      (∀ y : ℕ, y.Prime → y ≠ 2 → y ≠ 11 → y ∣ x + 1 → y ∈ D) := by
  have hD := Finset.insert_subset hwP (Finset.insert_subset hvP (Finset.insert_subset huP
    (Finset.insert_subset htP (Finset.insert_subset hsP (Finset.insert_subset hrP
      (Finset.insert_subset hqP (Finset.insert_subset hpP hCore)))))))
  exact least_exterior_lt_of_pure_cap hP E hD
    ((available_card_after_eight_inserts_le C p q r s t u v w).trans hCard) hm he hL hPure hCap

end OMA.Erdos1052Z11ExteriorCapAfterEightInserts
