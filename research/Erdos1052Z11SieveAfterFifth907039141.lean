import Erdos1052Z11SieveAfter738197503And1289301463
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SieveAfterFifth907039141

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11SieveAfter738197503 (coreWith738)
open OMA.Erdos1052Z11SourcesAfter10307263
  (targets smallSources largeSourceBound unique_source_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263
open private single_cofactor from Erdos1052Z11SieveAfter738197503And1289301463

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The core after 738197503 fourth and 907039141 fifth. -/
def coreWithFifth : Finset ℕ := insert 907039141 coreWith738

/-- The core with the selected sixth prime included. -/
def coreWithSixth (r : ℕ) : Finset ℕ := insert r coreWithFifth

/-- Extend the fifth-prime core by both candidates for the sixth place. -/
def coreWithBothCandidates : Finset ℕ := insert 1289301463 (coreWithSixth 959512447)

private theorem below_cutoff_of_twice {c : ℕ} (h : 2 * c ≤ 2147483648) :
    c ≤ 1073741824 := by omega

private theorem no_source_at_composite_cofactor_one {p c d : ℕ}
    (hp : p.Prime) (h2 : 2 ∣ p + 1) (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1)
    (hHi : p + 1 < 2 * (2 * c))
    (hDvd : d ∣ 2 * c - 1) (hDLo : 2 ≤ d) (hDHi : d < 2 * c - 1) : False := by
  obtain ⟨k, hk⟩ := hc.mul_dvd_of_dvd_of_dvd h2 hd
  have heq := single_cofactor hHi hk
  exact Nat.not_prime_of_dvd_of_lt hDvd hDLo hDHi (heq ▸ hp)

/-- The exterior simple primes above 1289301463 and at most 2147483647 are classified. -/
theorem small_cases_above_1289301463_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFourth : ∀ q ∈ P, q ∉ coreWith453 → 738197503 ≤ q) (h907 : 907039141 ∈ P)
    (hp : p ∈ P) (hp738 : p ∉ coreWith738) (hp907 : p ≠ 907039141)
    (hpLo : 1289301464 ≤ p) (hHi : p ≤ 2147483647) :
    p = 1714871047 ∨ p = 2147477503 ∨ p = 2147483647 := by
  have hpCore : p ∉ coreWith103 :=
    fun h => hp738 ((by decide : coreWith103 ⊆ coreWith738) h)
  have hPrior {q : ℕ} (hq : q ∈ P) (hOut : q ∉ coreWith738) (hLimit : q ≤ 1289301463) :
      q = 907039141 ∨ q = 959512447 ∨ q = 1289301463 :=
    OMA.Erdos1052Z11SieveAfter738197503.small_cases_of_balance
      hP E hm4 he4 hC h779 h870 h453 hFourth hq hOut hLimit
  obtain ⟨hpPrime, hpOdd⟩ := hP p hp
  have hF := facts hP (supported_eleven (e := e)) E
  have h2 := two_dvd_succ (hpPrime.odd_of_ne_two hpOdd)
  have hLimit : p + 1 ≤ 2147483648 := Nat.succ_le_succ hHi
  have hSourceCut : ∀ c ∈ ({87093247, 77948683} : Finset ℕ),
      c ∈ targets ∧ (∀ q ∈ smallSources c, 2147483648 ≤ q) ∧
      2147483648 ≤ largeSourceBound c := by decide +kernel
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hc11' : c ∉ ({11} : Finset ℕ) := by simpa using hc11
    have hcTwice := (two_mul_le hc hc2 hpPrime hpOdd hcd).trans hLimit
    have hcBound := below_cutoff_of_twice hcTwice
    have hcP := hF.1 c hc hc2 hc11' p hp hcd
    by_cases hc738 : c ∈ coreWith738
    · by_contra hcOut
      have hcCases : c = 738197503 ∨ c = 453519571 ∨ c ∈ ({87093247, 77948683} : Finset ℕ) := by
        simpa only [coreWith738, coreWith453, coreWithTwo, Finset.mem_insert, Finset.mem_singleton,
          hcOut, or_false] using hc738
      rcases hcCases with rfl | rfl | hcExtra
      · exact no_source_at_composite_cofactor_one hpPrime h2 (by decide) hcd
          (hLimit.trans_lt (by decide)) (by decide : 5 ∣ 1476395005) (by decide) (by decide)
      · exact hp907 (hF.2.2.1 453519571 hc hc2 hc11' p hp 907039141 h907 hcd (by decide))
      · obtain ⟨hcT, hSrcSmall, hSrcLarge⟩ := hSourceCut c hcExtra
        obtain ⟨q, ⟨hq, hqd, hcase⟩, _⟩ :=
          unique_source_cases_of_balance hP E hm4 he4 hC hcP hcT
        have heq := hF.2.2.1 c hc hc2 hc11' p hp q hq hcd hqd
        have hqLo := hcase.elim (hSrcSmall q) (fun h => hSrcLarge.trans h)
        exact (not_le_of_gt (Nat.lt_succ_of_le hHi)) (heq.symm ▸ hqLo)
    · rcases hPrior hcP hc738 (hcBound.trans (by decide)) with rfl | rfl | rfl
      · exact (no_source_at_composite_cofactor_one hpPrime h2 (by decide) hcd
          (hLimit.trans_lt (by decide)) (by decide : 43 ∣ 1814078281) (by decide) (by decide)).elim
      · exact (no_source_at_composite_cofactor_one hpPrime h2 (by decide) hcd
          (hLimit.trans_lt (by decide)) (by decide : 3593 ∣ 1919024893) (by decide) (by decide)).elim
      · exact ((by decide : ¬ 1289301463 ≤ 1073741824) hcBound).elim
  by_cases hSmall : p ≤ 1714871047
  · left
    have hmem := supported_interval_cases hP E hm4 he4 hC hp hpCore hFactors
      ((by decide : 30523381 ≤ 1289301464).trans hpLo) (hSmall.trans_lt (by decide))
    have hNo1319 : p ≠ 1319329663 := by
      intro heq
      subst p
      have hcPrime := (hP 10307263 (hC (by decide))).1
      have hSourceEq := hF.2.2.1 10307263 hcPrime (by decide) (by decide)
        1319329663 hp 453519571 h453 (by decide) (by decide)
      exact (by decide : 1319329663 ≠ 453519571) hSourceEq
    have hChecked : ∀ q ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
        1289301464 ≤ q → q ≤ 1714871047 → q ≠ 1319329663 → q = 1714871047 := by decide
    exact hChecked p hmem hpLo hSmall hNo1319
  · right
    exact OMA.Erdos1052Z11SieveAfter1714871047.interval_cases_of_balance hP E hm4 he4 hC hp hpCore
      hFactors (Nat.lt_of_not_ge hSmall) (Nat.lt_succ_of_le hHi)

/-- With one of the two sixth-prime profiles, these are the only exterior simple primes
at most 2147483647. -/
theorem small_cases_of_balance {m e p r : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFourth : ∀ q ∈ P, q ∉ coreWith453 → 738197503 ≤ q) (h907 : 907039141 ∈ P)
    (hProfile : (r = 959512447 ∧ 1289301463 ∉ P) ∨ (r = 1289301463 ∧ 959512447 ∉ P))
    (hp : p ∈ P) (hpOut : p ∉ coreWithSixth r) (hHi : p ≤ 2147483647) :
    p = 1714871047 ∨ p = 2147477503 ∨ p = 2147483647 := by
  have hp738 : p ∉ coreWith738 :=
    fun h => hpOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hp907 : p ≠ 907039141 :=
    fun h => hpOut (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
  have hpLo : 1289301464 ≤ p := by
    by_contra hn
    have hpSmall : p ≤ 1289301463 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hn)
    rcases OMA.Erdos1052Z11SieveAfter738197503.small_cases_of_balance
      hP E hm4 he4 hC h779 h870 h453 hFourth hp hp738 hpSmall with h | rfl | rfl
    · exact hp907 h
    · rcases hProfile with ⟨rfl, _⟩ | ⟨_, hNo959⟩
      · exact hpOut (Finset.mem_insert_self _ _)
      · exact hNo959 hp
    · rcases hProfile with ⟨_, hNo1289⟩ | ⟨rfl, _⟩
      · exact hNo1289 hp
      · exact hpOut (Finset.mem_insert_self _ _)
  exact small_cases_above_1289301463_of_balance hP E hm4 he4 hC h779 h870 h453 hFourth h907
    hp hp738 hp907 hpLo hHi

/-- With both sixth-prime candidates in the core, these are the only exterior simple
primes at most 2147483647. -/
theorem small_cases_with_both_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFourth : ∀ q ∈ P, q ∉ coreWith453 → 738197503 ≤ q) (h907 : 907039141 ∈ P)
    (hp : p ∈ P) (hpOut : p ∉ coreWithBothCandidates) (hHi : p ≤ 2147483647) :
    p = 1714871047 ∨ p = 2147477503 ∨ p = 2147483647 := by
  have hp738 : p ∉ coreWith738 :=
    fun h => hpOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have hp907 : p ≠ 907039141 :=
    fun h => hpOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h))))
  have hpLo : 1289301464 ≤ p := by
    by_contra hn
    have hpSmall : p ≤ 1289301463 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hn)
    rcases OMA.Erdos1052Z11SieveAfter738197503.small_cases_of_balance
      hP E hm4 he4 hC h779 h870 h453 hFourth hp hp738 hpSmall with h | rfl | rfl
    · exact hp907 h
    · exact hpOut (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact hpOut (Finset.mem_insert_self _ _)
  exact small_cases_above_1289301463_of_balance hP E hm4 he4 hC h779 h870 h453 hFourth h907
    hp hp738 hp907 hpLo hHi

/-- Every simple prime outside the fifth-prime core is at least 959512447. -/
theorem further_ge_after_fifth_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFourth : ∀ q ∈ P, q ∉ coreWith453 → 738197503 ≤ q)
    (hp : p ∈ P) (hpOut : p ∉ coreWithFifth) : 959512447 ≤ p := by
  by_cases hHi : p ≤ 1289301463
  · have hp738 : p ∉ coreWith738 := fun h => hpOut (Finset.mem_insert_of_mem h)
    rcases OMA.Erdos1052Z11SieveAfter738197503.small_cases_of_balance
      hP E hm4 he4 hC h779 h870 h453 hFourth hp hp738 hHi with rfl | rfl | rfl
    · exact (hpOut (Finset.mem_insert_self _ _)).elim
    · exact le_rfl
    · decide
  · exact (by decide : 959512447 ≤ 1289301463).trans (Nat.le_of_lt (Nat.lt_of_not_ge hHi))

/-- After adding 959512447 to the fifth-prime core, the next simple prime is at least 1289301463. -/
theorem further_ge_after_959512447_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFourth : ∀ q ∈ P, q ∉ coreWith453 → 738197503 ≤ q)
    (hp : p ∈ P) (hpOut : p ∉ coreWithSixth 959512447) : 1289301463 ≤ p := by
  by_cases hHi : p ≤ 1289301463
  · have hp738 : p ∉ coreWith738 :=
      fun h => hpOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    rcases OMA.Erdos1052Z11SieveAfter738197503.small_cases_of_balance
      hP E hm4 he4 hC h779 h870 h453 hFourth hp hp738 hHi with rfl | rfl | rfl
    · exact (hpOut (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).elim
    · exact (hpOut (Finset.mem_insert_self _ _)).elim
    · exact le_rfl
  · exact Nat.le_of_lt (Nat.lt_of_not_ge hHi)

end OMA.Erdos1052Z11SieveAfterFifth907039141
