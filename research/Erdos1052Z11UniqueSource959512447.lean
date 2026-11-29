import Erdos1052Z11AssignedSource959512447
import Erdos1052Z11LowerCutsAfterSource959512447
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11UniqueSource959512447

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open OMA.Erdos1052Z11LowerCutAtSixth959512447
  (coreWithFourSources further_ge_of_balance core_subset_of_conditions)
open OMA.Erdos1052Z11AssignedSource959512447 (assigned_source959512447_cases)
open OMA.Erdos1052Z11LowerCutsAfterSource959512447
  (coreWithSource further_ge_of_168874190671 further_ge_of_675496762687)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private five_dvd_seed unique_simple_source from Erdos1052Z11SourcesAt46137211
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

set_option maxRecDepth 16384

/-- A bounded exterior source is assigned to its core factor when each smaller core prime
is already supplied and all exterior primes exceed the cofactor bound. -/
theorem minimal_factor_of_bounded_source_for_core {m e p c N L : ℕ} {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : S ⊆ P)
    (hSmall : ∀ q ∈ S, q < L → q = 5 ∨ q = 61 ∨ ∃ s ∈ S, q ∣ s + 1)
    (hFloor : ∀ q ∈ P, q ∉ S → L ≤ q)
    (hc : c ∈ P) (hp : p ∈ P) (hpOut : p ∉ S) (hd : c ∣ p + 1)
    (hN : N ≤ L) (hHi : p < 2 * c * N - 1) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q := by
  obtain ⟨hcPrime, hc2⟩ := hP c hc
  obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2
    ((Nat.coprime_primes Nat.prime_two hcPrime).mpr hc2.symm) hd
  have hkPos : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.mul_zero] at hk
    exact Nat.succ_ne_zero p hk
  have hkHi : k < N := by
    by_contra! h
    have hGe := Nat.mul_le_mul_left (2 * c) h
    rw [← hk] at hGe
    omega
  obtain ⟨F1, _, F3, F4, _, _, _, F8⟩ := facts hP (supported_eleven (e := e)) E
  intro q hq hq2 hq11 hqd
  by_contra! hqLo
  have hqk : q ∣ k := (hq.dvd_mul.mp (hk ▸ hqd)).resolve_left (fun hqLeft => by
    rcases hq.dvd_mul.mp hqLeft with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    · exact (ne_of_lt hqLo) ((Nat.prime_dvd_prime_iff_eq hq hcPrime).mp h))
  have hqSmall := ((Nat.le_of_dvd hkPos hqk).trans_lt hkHi).trans_le hN
  have hqP := F1 q hq hq2 hq11 p hp hqd
  have hqCore : q ∈ S := by
    by_contra hqOut
    exact (not_le_of_gt hqSmall) (hFloor q hqP hqOut)
  rcases hSmall q hqCore hqSmall with rfl | rfl | ⟨s, hs, hsd⟩
  · exact F4 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) p hp hqd
  · exact F8 61 (by decide) (by decide) (by decide)
      (sixty_one_dvd_eleven_pow_add_one he4) p hp hqd
  · exact hpOut ((F3 q hq hq2 hq11 p hp s (hCore hs) hqd hsd).symm ▸ hs)

/-- In this core, the cofactor of a bounded source cannot include an available smaller odd prime. -/
theorem minimal_factor_of_bounded_source {m e p c N : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWithFourSources ⊆ P)
    (hc : c ∈ P) (hp : p ∈ P) (hpOut : p ∉ coreWithFourSources) (hd : c ∣ p + 1)
    (hN : N ≤ 228223) (hHi : p < 2 * c * N - 1) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q := by
  have hSmall : ∀ q ∈ coreWithFourSources, q < 228223 →
      q = 5 ∨ q = 61 ∨ ∃ s ∈ coreWithFourSources, q ∣ s + 1 := by decide +kernel
  have hFloor (q : ℕ) (hq : q ∈ P) (hOut : q ∉ coreWithFourSources) : 228223 ≤ q :=
    (by decide : 228223 ≤ 165319885331).trans (further_ge_of_balance hP E hCore hq hOut)
  exact minimal_factor_of_bounded_source_for_core hP E hm4 he4 hCore hSmall hFloor hc hp hpOut hd hN hHi

/-- The source bound holds for every simple supplier of 959512447 in this core. -/
theorem source_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWithFourSources ⊆ P)
    (hp : p ∈ P) (hd : 959512447 ∣ p + 1) :
    p = 168874190671 ∨ p = 675496762687 ∨ 5108444267827 ≤ p := by
  by_cases hFar : 5108444267827 ≤ p
  · exact Or.inr (Or.inr hFar)
  have hNoCoreSource : ∀ s ∈ coreWithFourSources, ¬ 959512447 ∣ s + 1 := by decide
  have hpOut : p ∉ coreWithFourSources := fun h => hNoCoreSource p h hd
  exact assigned_source959512447_cases (hP p hp).1 (hP p hp).2 hd
    (minimal_factor_of_bounded_source hP E hm4 he4 hCore (hCore (by decide)) hp hpOut hd
      (by decide : 2662 ≤ 228223) (lt_of_not_ge hFar))

/-- The simple source of 959512447 exists and is unique. -/
theorem unique_source_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWithFourSources ⊆ P) :
    ∃! p, p ∈ P ∧ 959512447 ∣ p + 1 ∧
      (p = 168874190671 ∨ p = 675496762687 ∨ 5108444267827 ≤ p) := by
  have hc : 959512447 ∈ P := hCore (by decide)
  have hcPrime := (hP 959512447 hc).1
  have hTwo : ¬ 959512447 ∣ 2 ^ m + 1 :=
    no_even_seed_of_mod_four hcPrime (by decide) (by omega)
  have hEleven : ¬ 959512447 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm]
    exact no_even_seed_of_mod_four hcPrime (by decide) (by omega)
  obtain ⟨p, ⟨hp, hd⟩, hUnique⟩ := unique_simple_source hP E hc (by decide) hTwo hEleven
  exact ⟨p, ⟨hp, hd, source_cases_of_balance hP E hm4 he4 hCore hp hd⟩,
    fun q hq => hUnique q ⟨hq.1, hq.2.1⟩⟩

/-- The unique simple source and the two cutoffs for the expanded core, on n. -/
theorem source_and_cutoffs {n : ℕ}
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
    ∃! s, s.Prime ∧ s ≠ 2 ∧ s ≠ 11 ∧ s ∣ n ∧ 959512447 ∣ s + 1 ∧
      (s = 168874190671 ∨ s = 675496762687 ∨ 5108444267827 ≤ s) ∧
      (s = 168874190671 →
        ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWithSource s → 7854773060503 ≤ p) ∧
      (s = 675496762687 →
        ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWithSource s → 218890844147 ≤ p) := by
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
  obtain ⟨s, ⟨hsP, hsd, hCases⟩, hUnique⟩ := unique_source_of_balance hP E hm4 he4 hCore
  have hs11 : s ≠ 11 := by simpa using (Finset.mem_filter.mp hsP).2
  have hsn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hsP).1)
  refine ⟨s, ⟨(hP s hsP).1, (hP s hsP).2, hs11, hsn, hsd, hCases, ?_, ?_⟩, ?_⟩
  · intro heq p hp hp2 hp11 hd hout
    subst s
    exact further_ge_of_168874190671 hP E (Finset.insert_subset hsP hCore)
      (hmem hp hp2 hp11 hd) hout
  · intro heq p hp hp2 hp11 hd hout
    subst s
    exact further_ge_of_675496762687 hP E (Finset.insert_subset hsP hCore)
      (hmem hp hp2 hp11 hd) hout
  · intro q hq
    obtain ⟨hqPrime, hq2, hq11, hqn, hqd, hqc, _, _⟩ := hq
    exact hUnique q ⟨hmem hqPrime hq2 hq11 hqn, hqd, hqc⟩

end OMA.Erdos1052Z11UniqueSource959512447
