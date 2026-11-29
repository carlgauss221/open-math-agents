import Erdos1052Z11SourcesAt46137211
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11UniqueSource1714871047

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open private cell source_cases unique_simple_source from Erdos1052Z11SourcesAt46137211
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def witness : ℕ → ℕ
  | 4 | 64 | 484 => 5
  | 16 => 11
  | 22 => 43
  | 88 | 256 => 7
  | 121 => 4931
  | 352 => 29
  | _ => 3

/-- Every simple source of 1714871047 has cofactor 1 or cofactor at least 1024. -/
theorem source1714871047_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hc : (1714871047 : ℕ).Prime) (hp : p ∈ P) (hd : 1714871047 ∣ p + 1) :
    p = 3429742093 ∨ 3512055904255 ≤ p := by
  obtain ⟨k, hk, hCases⟩ := source_cases hP E hm4 he4 hC hp (by decide) hc hd
    (K := 1024) (exceptions := {1}) (witness := witness) (by decide) (by decide +kernel)
  rcases hCases with hOne | hFar
  · left
    have hk1 := Finset.mem_singleton.mp hOne
    omega
  · right
    omega

/-- When 1714871047 is present, its source is simple and unique. -/
theorem unique_source1714871047_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hc : 1714871047 ∈ P) :
    ∃! p, p ∈ P ∧ 1714871047 ∣ p + 1 ∧ (p = 3429742093 ∨ 3512055904255 ≤ p) := by
  have hPrime := (hP 1714871047 hc).1
  have hTwo : ¬ 1714871047 ∣ 2 ^ m + 1 :=
    no_even_seed_of_mod_four hPrime (by decide) (by omega)
  have hEleven : ¬ 1714871047 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm]
    exact no_even_seed_of_mod_four hPrime (by decide) (by omega)
  obtain ⟨p, ⟨hp, hd⟩, hUnique⟩ := unique_simple_source hP E hc (by decide) hTwo hEleven
  exact ⟨p, ⟨hp, hd, source1714871047_cases_of_balance hP E hm4 he4 hC hPrime hp hd⟩,
    fun q hq => hUnique q ⟨hq.1, hq.2.1⟩⟩

end OMA.Erdos1052Z11UniqueSource1714871047
