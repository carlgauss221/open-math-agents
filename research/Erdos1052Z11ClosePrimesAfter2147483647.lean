import Erdos1052Z11CloseSourcesAfterSixth
import Erdos1052Z11SixthAfterFifth907039141
import Erdos1052Z11LowerCutAtSixth959512447
import Erdos1052Z11SieveAfter2147483647
import Erdos1052Z11NoLargeFactorsBelow3832102868
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ClosePrimesAfter2147483647

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11SieveAfterFifth907039141 (coreWithFifth coreWithSixth small_cases_of_balance)
open OMA.Erdos1052Z11SixthAfterFifth907039141 (coreWithSeventh coreWithEighth continuation_of_balance)
open OMA.Erdos1052Z11RequiredAfter738197503 (closeSources)
open OMA.Erdos1052Z11CloseSourcesAfterSixth (at_least_three_close_sources)
open OMA.Erdos1052Z11SourcesAfter10307263
  (targets smallSources largeSourceBound unique_source_cases_of_balance)
open OMA.Erdos1052Z11SieveAfter2147483647 (interval_cases_of_balance)
open OMA.Erdos1052Z11NoLargeFactorsBelow3832102868 (not_dvd_succ)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.Erdos1052Z11CloseAbsence907After738197503 (fifth_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime453519571 from Erdos1052Z11FourthAfter453519571
open private prime907039141 from Erdos1052Z11FifthAfter907039141
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private single_cofactor from Erdos1052Z11SieveAfter738197503And1289301463
open private prime2618044087 prime3429742051 from Erdos1052Z11LowerCutAtSixth959512447

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def coreWithNinth (r : ℕ) : Finset ℕ := insert 2147483647 (coreWithEighth r)

private def largeFactors : Finset ℕ := {738197503, 907039141, 959512447, 1289301463}
private def closeTargets : Finset ℕ := {77948683, 87093247}

/-- The four close source primes exhaust this interval beyond the ninth prime. -/
theorem small_cases_after_ninth_of_balance {m e p r : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFourth : ∀ q ∈ P, q ∉ coreWith453 → 738197503 ≤ q) (h907 : 907039141 ∈ P)
    (hProfile : (r = 959512447 ∧ 1289301463 ∉ P) ∨ (r = 1289301463 ∧ 959512447 ∉ P))
    (hp : p ∈ P) (hpOut : p ∉ coreWithNinth r) (hpHi : p ≤ 3832102867) :
    p ∈ closeSources := by
  have hLo (q : ℕ) (hq : q ∈ P) (hout : q ∉ coreWithNinth r) : 2147483647 < q := by
    by_contra! hlo
    have hout6 : q ∉ coreWithSixth r := fun h =>
      hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
    rcases small_cases_of_balance hP E hm4 he4 hC h779 h870 h453 hFourth h907 hProfile
        hq hout6 hlo with rfl | rfl | rfl <;>
      exact hout (by simp [coreWithNinth, coreWithEighth, coreWithSeventh])
  have hr : r ∈ ({959512447, 1289301463} : Finset ℕ) := by
    rcases hProfile with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hIncluded : ∀ r ∈ ({959512447, 1289301463} : Finset ℕ),
      coreWith103 ⊆ coreWithNinth r := by decide
  have hpCore : p ∉ coreWith103 := fun h => hpOut (hIncluded r hr h)
  have hRem : ∀ r ∈ ({959512447, 1289301463} : Finset ℕ), ∀ c ∈ coreWithNinth r,
      c ∉ coreWith103 → c ∉ largeFactors → c ∉ closeTargets →
      c = 453519571 ∨ c = 1714871047 ∨ c = 2147477503 ∨ c = 2147483647 := by decide
  have hTargetSources : ∀ c ∈ closeTargets,
      c ∈ targets ∧ c ∉ ({11} : Finset ℕ) ∧
      (∀ q ∈ smallSources c, q ∈ closeSources ∨ 3832102867 < q) ∧
      3832102867 < largeSourceBound c := by decide
  have hF := facts hP (supported_eleven (e := e)) E
  by_contra hpSource
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hcNot11 : c ∉ ({11} : Finset ℕ) := by simpa using hc11
    have hcP := hF.1 c hc hc2 hcNot11 p hp hd
    have hcSize := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hd
    have hcCore : c ∈ coreWithNinth r := by
      by_contra hcOut
      have hcLo := hLo c hcP hcOut
      omega
    by_contra hcOut
    have hcLarge : c ∉ largeFactors := fun h =>
      not_dvd_succ (hP p hp).1 (hP p hp).2 hpHi h hd
    have hcTarget : c ∉ closeTargets := by
      intro h
      obtain ⟨hcT, hcK, hSmall, hLarge⟩ := hTargetSources c h
      obtain ⟨q, ⟨hq, hqD, hqCase⟩, _⟩ :=
        unique_source_cases_of_balance hP E hm4 he4 hC hcP hcT
      have heq := hF.2.2.1 c hc hc2 hcK p hp q hq hd hqD
      rcases hqCase with hqSmall | hqLarge
      · rcases hSmall q hqSmall with hqSource | hqHi
        · exact hpSource (heq.symm ▸ hqSource)
        · exact (not_lt_of_ge hpHi) (heq.symm ▸ hqHi)
      · exact (not_lt_of_ge hpHi) (heq.symm ▸ hLarge.trans_le hqLarge)
    rcases hRem r hr c hcCore hcOut hcLarge hcTarget with rfl | rfl | rfl | rfl
    · have heq := hF.2.2.1 453519571 hc hc2 hcNot11 p hp 907039141 h907 hd (by decide)
      exact hpOut (heq.symm ▸ (by simp [coreWithNinth, coreWithEighth, coreWithSeventh,
        coreWithSixth, coreWithFifth] : 907039141 ∈ coreWithNinth r))
    · obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 1714871047).mul_dvd_of_dvd_of_dvd
        (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
      have heq : p = 3429742093 := single_cofactor (by omega : p + 1 < 2 * 3429742094) hk
      exact hpSource (heq.symm ▸ (by decide : 3429742093 ∈ closeSources))
    · omega
    · omega
  rcases interval_cases_of_balance hP E hm4 he4 hC hp hpCore hFactors (hLo p hp hpOut) hpHi with rfl | rfl
  · exact hpSource (by decide)
  · have h1933 : 1933 ∈ P := hC (by decide)
    have heq := hF.2.2.1 1933 (hP _ h1933).1 (by decide) (by decide)
      3529240471 hp 87093247 h870 (by decide) (by decide)
    exact (by decide : (3529240471 : ℕ) ≠ 87093247) heq

/-- The interval classification on the simple prime divisors of n. -/
theorem further_divisor_cases {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hEither : ¬ 959512447 ∣ n ∨ ¬ 1289301463 ∣ n) :
    ∃ r, (r = 959512447 ∨ r = 1289301463) ∧ r.Prime ∧ r ∣ n ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWithNinth r →
        p ≤ 3832102867 → p ∈ closeSources := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hC : coreWith103 ⊆ P := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11⟩ := core_primes q hq
    exact hmem hqPrime hq2 hq11 (hD q hq)
  obtain ⟨_, _, _, hFourth⟩ := fourth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  obtain ⟨h907, _⟩ := fifth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  have hFloor (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith453) : 738197503 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    exact hFourth q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hqo
  have h779P := hmem prime77948683 (by decide) (by decide) h779
  have h870P := hmem prime87093247 (by decide) (by decide) h870
  have h453P := hmem prime453519571 (by decide) (by decide) h453
  have h907P := hmem prime907039141 (by decide) (by decide) h907
  obtain ⟨r, hrCase, hr, _, _⟩ :=
    continuation_of_balance hP E hm4 he4 hC h779P h870P h453P h907P hFloor
  have hProfile : (r = 959512447 ∧ 1289301463 ∉ P) ∨ (r = 1289301463 ∧ 959512447 ∉ P) := by
    rcases hrCase with rfl | rfl
    · exact Or.inl ⟨rfl, fun hp => (hEither.resolve_left (fun hNo => hNo (hpd hr))) (hpd hp)⟩
    · exact Or.inr ⟨rfl, fun hp => (hEither.resolve_right (fun hNo => hNo (hpd hr))) (hpd hp)⟩
  refine ⟨r, hrCase, (hP r hr).1, hpd hr, ?_⟩
  intro p hp hp2 hp11 hpdv hpOut hpHi
  exact small_cases_after_ninth_of_balance hP E hm4 he4 hC h779P h870P h453P hFloor h907P
    hProfile (hmem hp hp2 hp11 hpdv) hpOut hpHi

/-- In either one-candidate profile the tenth prime is one of the two least source primes. -/
theorem tenth_divisor_cases {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hEither : ¬ 959512447 ∣ n ∨ ¬ 1289301463 ∣ n) :
    ∃ r, (r = 959512447 ∨ r = 1289301463) ∧ r.Prime ∧ r ∣ n ∧
      ∃ p, (p = 2618044087 ∨ p = 3429742051) ∧ p.Prime ∧ p ∣ n ∧ p ∉ coreWithNinth r ∧
        ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWithNinth r → p ≤ q := by
  obtain ⟨r, hr, hrPrime, hrD, hCases⟩ :=
    further_divisor_cases h hS hm4 he4 hD h779 h870 h453 hThird hEither
  have hOut : ∀ r ∈ ({959512447, 1289301463} : Finset ℕ),
      ∀ p ∈ ({2618044087, 3429742051} : Finset ℕ), p ∉ coreWithNinth r := by decide
  have hrMem : r ∈ ({959512447, 1289301463} : Finset ℕ) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
  refine ⟨r, hr, hrPrime, hrD, ?_⟩
  by_cases h2618 : 2618044087 ∣ n
  · refine ⟨2618044087, Or.inl rfl, prime2618044087, h2618, hOut r hrMem _ (by decide), ?_⟩
    intro q hq hq2 hq11 hqd hqo
    by_cases hHi : q ≤ 3832102867
    · exact (by decide : ∀ q ∈ closeSources, 2618044087 ≤ q) q (hCases q hq hq2 hq11 hqd hqo hHi)
    · exact (by decide : 2618044087 ≤ 3832102867).trans (Nat.le_of_lt (lt_of_not_ge hHi))
  · have h3425 : 3429742051 ∣ n := by
      by_contra hNo
      have hSub : closeSources.filter (fun p => p ∣ n) ⊆ ({3429742093, 3832102867} : Finset ℕ) := by
        intro p hp
        obtain ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
        simp only [closeSources, Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl | rfl | rfl
        · exact (h2618 hpD).elim
        · exact (hNo hpD).elim
        · decide
        · decide
      have hSmall := Finset.card_le_card hSub
      have hCount := at_least_three_close_sources h hS hm4 he4 hD h779 h870 h453 hThird hEither
      have hTwo : ({3429742093, 3832102867} : Finset ℕ).card = 2 := by decide
      exact (by decide : ¬ (3 : ℕ) ≤ 2) (hCount.trans (hSmall.trans (le_of_eq hTwo)))
    refine ⟨3429742051, Or.inr rfl, prime3429742051, h3425, hOut r hrMem _ (by decide), ?_⟩
    intro q hq hq2 hq11 hqd hqo
    by_cases hHi : q ≤ 3832102867
    · have hNe : q ≠ 2618044087 := fun heq => h2618 (heq ▸ hqd)
      exact (by decide : ∀ q ∈ closeSources, q ≠ 2618044087 → 3429742051 ≤ q)
        q (hCases q hq hq2 hq11 hqd hqo hHi) hNe
    · exact (by decide : 3429742051 ≤ 3832102867).trans (Nat.le_of_lt (lt_of_not_ge hHi))

end OMA.Erdos1052Z11ClosePrimesAfter2147483647
