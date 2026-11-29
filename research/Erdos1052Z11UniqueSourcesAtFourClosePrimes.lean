import Erdos1052Z11UniqueSource959512447
import Erdos1052Z11AssignedSourcesAtFourClosePrimes
import Erdos1052Z11AssignedSource3429742051
import Erdos1052Z11NoSeed3429742093
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11UniqueSourcesAtFourClosePrimes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11RequiredAfter738197503 (closeSources)
open OMA.Erdos1052Z11LowerCutAtSixth959512447
  (coreWithFourSources further_ge_of_balance core_subset_of_conditions)
open OMA.Erdos1052Z11AssignedSourcesAtFourClosePrimes
open OMA.Erdos1052Z11AssignedSource3429742051 (assigned_source3429742051_ge)
open OMA.Erdos1052Z11NoSeed3429742093 (no_seed_of_balance)
open OMA.Erdos1052Z11UniqueSource959512447 (minimal_factor_of_bounded_source)
open OMA.Erdos1052Z11LowerCutsAfterSource959512447 (coreWithSource further_ge_of_168874190671)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private unique_simple_source from Erdos1052Z11SourcesAt46137211
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384

def sourceOptions : ℕ → Finset ℕ
  | 2618044087 => {633566669053, 7372412148991}
  | 3429742093 => {9658153733887}
  | 3832102867 => {927368893813, 2697800418367}
  | _ => ∅

def sourceFloor : ℕ → ℕ
  | 2618044087 => 55753866876751
  | 3429742051 => 1565492040210745
  | 3429742093 => 154530459742207
  | 3832102867 => 20402115663907
  | _ => 0

private def cofactorLimit : ℕ → ℕ
  | 2618044087 => 10648
  | 3429742051 => 228223
  | 3429742093 => 22528
  | 3832102867 => 2662
  | _ => 0

private theorem core_has_no_source :
    ∀ c ∈ closeSources, ∀ p ∈ coreWithFourSources, ¬ c ∣ p + 1 := by decide +kernel

/-- The four source bounds apply without an assignment assumption. -/
theorem source_cases_of_balance {m e c p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWithFourSources ⊆ P)
    (hc : c ∈ closeSources) (hp : p ∈ P) (hd : c ∣ p + 1) :
    p ∈ sourceOptions c ∨ sourceFloor c ≤ p := by
  by_cases hFar : sourceFloor c ≤ p
  · exact Or.inr hFar
  have hIn : closeSources ⊆ coreWithFourSources := by decide
  have hOut : p ∉ coreWithFourSources := fun hp' => core_has_no_source c hc p hp' hd
  have hCheck : ∀ c ∈ closeSources, cofactorLimit c ≤ 228223 ∧
      sourceFloor c = 2 * c * cofactorLimit c - 1 := by decide
  obtain ⟨hSize, heq⟩ := hCheck c hc
  have hmin := minimal_factor_of_bounded_source hP E hm4 he4 hCore (hCore (hIn hc)) hp hOut hd
    hSize (heq ▸ lt_of_not_ge hFar)
  simp only [closeSources, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · rcases assigned_source2618044087_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | rfl | rfl | h
    · have hLo := further_ge_of_balance hP E hCore hp hOut
      exact ((by decide : ¬ 165319885331 ≤ 115193939827) hLo).elim
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr h
  · exact Or.inr (assigned_source3429742051_ge (hP p hp).1 (hP p hp).2 hd hmin)
  · rcases assigned_source3429742093_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | h
    · exact Or.inl (by decide)
    · exact Or.inr h
  · rcases assigned_source3832102867_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | rfl | h
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr h

/-- Each of the four close primes has a unique simple source. -/
theorem unique_source_of_balance {m e c : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWithFourSources ⊆ P)
    (hc : c ∈ closeSources) :
    ∃! p, p ∈ P ∧ c ∣ p + 1 ∧ (p ∈ sourceOptions c ∨ sourceFloor c ≤ p) := by
  have hIn : closeSources ⊆ coreWithFourSources := by decide
  have hcP := hCore (hIn hc)
  have hc11 := (by decide : ∀ q ∈ closeSources, q ≠ 11) c hc
  have hSeeds : (¬ c ∣ 2 ^ m + 1) ∧ (¬ c ∣ 1 + 11 ^ e) := by
    by_cases hcSpecial : c = 3429742093
    · subst c
      exact no_seed_of_balance hP E hm4 he4 hCore
    · have hcMod := (by decide : ∀ q ∈ closeSources, q ≠ 3429742093 → q % 4 = 3) c hc hcSpecial
      refine ⟨no_even_seed_of_mod_four (hP c hcP).1 hcMod (by omega), ?_⟩
      rw [Nat.add_comm]
      exact no_even_seed_of_mod_four (hP c hcP).1 hcMod (by omega)
  obtain ⟨p, ⟨hp, hd⟩, hUnique⟩ := unique_simple_source hP E hcP hc11 hSeeds.1 hSeeds.2
  exact ⟨p, ⟨hp, hd, source_cases_of_balance hP E hm4 he4 hCore hc hp hd⟩,
    fun q hq => hUnique q ⟨hq.1, hq.2.1⟩⟩

private theorem prime168874190671 : (168874190671 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide)
    [2, 3, 5, 149, 601, 62861] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- In the first source alternative for 959512447, the two smaller source lists are excluded. -/
theorem source_floor_after_168874190671 {m e c p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWithFourSources ⊆ P)
    (hs : 168874190671 ∈ P) (hc : c = 2618044087 ∨ c = 3832102867)
    (hp : p ∈ P) (hd : c ∣ p + 1) :
    sourceFloor c ≤ p := by
  have hC : c ∈ closeSources := by rcases hc with rfl | rfl <;> decide
  have hNo : ∀ c ∈ closeSources, ¬ c ∣ 168874190672 := by decide
  have hOut : p ∉ coreWithSource 168874190671 := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hNo c hC hd
    · exact core_has_no_source c hC p h hd
  have hlo := further_ge_of_168874190671 hP E (Finset.insert_subset hs hCore) hp hOut
  have hLt : ∀ p ∈ sourceOptions c, p < 7854773060503 := by rcases hc with rfl | rfl <;> decide
  exact (source_cases_of_balance hP E hm4 he4 hCore hC hp hd).resolve_left
    (fun hp' => (not_le_of_gt (hLt p hp')) hlo)

/-- The four unique simple sources and their bounds, directly on n. -/
theorem unique_source_divisors {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1289 : ¬ 1289301463 ∣ n)
    (h2618 : 2618044087 ∣ n) (h3425 : 3429742051 ∣ n)
    (h3429 : 3429742093 ∣ n) (h3832 : 3832102867 ∣ n) :
    ∀ c ∈ closeSources,
      ∃! p, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ∣ n ∧ c ∣ p + 1 ∧
        (p ∈ sourceOptions c ∨ sourceFloor c ≤ p) ∧
        (168874190671 ∣ n → c = 2618044087 ∨ c = 3832102867 → sourceFloor c ≤ p) := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hCore : coreWithFourSources ⊆ P :=
    core_subset_of_conditions h hS hm4 he4 hD h779 h870 h453 hThird hNo1289 h2618 h3425 h3429 h3832
  intro c hc
  obtain ⟨p, ⟨hpP, hd, hCase⟩, hUnique⟩ := unique_source_of_balance hP E hm4 he4 hCore hc
  have hp11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hpP).2
  have hpn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1)
  refine ⟨p, ⟨(hP p hpP).1, (hP p hpP).2, hp11, hpn, hd, hCase, ?_⟩, ?_⟩
  · intro hs hcases
    exact source_floor_after_168874190671 hP E hm4 he4 hCore
      (hmem prime168874190671 (by decide) (by decide) hs) hcases hpP hd
  · intro r hr
    obtain ⟨hrP, hr2, hr11, hrN, hrD, hrCase, _⟩ := hr
    exact hUnique r ⟨hmem hrP hr2 hr11 hrN, hrD, hrCase⟩

end OMA.Erdos1052Z11UniqueSourcesAtFourClosePrimes
