import Erdos1052Z11AfterMissing1714871047
import Erdos1052Z11UniqueSource959512447
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourceSupportAtCore33

open scoped BigOperators
open OMA.Erdos1052Z11AfterMissing1714871047 (coreThroughTwelfth further_ge_of_balance)
open OMA.Erdos1052Z11UniqueSource959512447 (minimal_factor_of_bounded_source_for_core)
open private unique_simple_source from Erdos1052Z11SourcesAt46137211
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

set_option maxRecDepth 16384

/-- A bounded source of a core prime is assigned to that prime in the 33-prime core. -/
theorem minimal_factor_of_bounded_source {m e p c N : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreThroughTwelfth ⊆ P)
    (hc : c ∈ P) (hp : p ∈ P) (hpOut : p ∉ coreThroughTwelfth) (hd : c ∣ p + 1)
    (hN : N ≤ 228223) (hHi : p < 2 * c * N - 1) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q := by
  have hSmall : ∀ q ∈ coreThroughTwelfth, q < 228223 →
      q = 5 ∨ q = 61 ∨ ∃ s ∈ coreThroughTwelfth, q ∣ s + 1 := by decide +kernel
  have hFloor (q : ℕ) (hq : q ∈ P) (hOut : q ∉ coreThroughTwelfth) : 228223 ≤ q :=
    (by decide : 228223 ≤ 9511451597).trans (further_ge_of_balance hP E hCore hq hOut)
  exact minimal_factor_of_bounded_source_for_core hP E hm4 he4 hCore hSmall hFloor hc hp hpOut hd hN hHi

/-- A simple prime congruent to 3 modulo 4 has a unique simple source when both
seed exponents are even. -/
theorem unique_simple_source_of_mod_four {m e c : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hc : c ∈ P) (hc11 : c ≠ 11) (hc4 : c % 4 = 3)
    (hmEven : m % 2 = 0) (heEven : e % 2 = 0) :
    ∃! p, p ∈ P ∧ c ∣ p + 1 := by
  have hPrime := (hP c hc).1
  have hTwo : ¬ c ∣ 2 ^ m + 1 := no_even_seed_of_mod_four hPrime hc4 hmEven
  have hEleven : ¬ c ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm]
    exact no_even_seed_of_mod_four hPrime hc4 heEven
  exact unique_simple_source hP E hc hc11 hTwo hEleven

end OMA.Erdos1052Z11SourceSupportAtCore33
