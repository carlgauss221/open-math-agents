import Erdos1052Z11NextAfter738197503
import Erdos1052Z11SieveAfter1714871047
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SieveAfter738197503And1289301463

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11SieveAfter738197503 (coreWith738)
open OMA.Erdos1052Z11NextAfter738197503 (coreWith959)
open OMA.Erdos1052Z11SourcesAfter10307263
  (targets smallSources largeSourceBound unique_source_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The core when 738197503 is fourth, 959512447 fifth, and 1289301463 sixth. -/
def coreWith1289 : Finset ℕ := insert 1289301463 coreWith959

private theorem single_cofactor {p k u : ℕ} (hHi : p + 1 < 2 * u) (hk : p + 1 = u * k) :
    p = u - 1 := by
  have hkPos : 0 < k := by
    by_contra! h
    have hkZero : k = 0 := by omega
    simp [hkZero] at hk
  have hkSmall : k < 2 := by
    by_contra! h
    have hge := Nat.mul_le_mul_left u h
    rw [← hk, Nat.mul_comm u 2] at hge
    exact (not_lt_of_ge hge) hHi
  have hkOne : k = 1 := by omega
  rw [hkOne, Nat.mul_one] at hk
  omega

private theorem double_cofactor_cases {p k : ℕ} (hHi : p ≤ 2147483647)
    (hk : p + 1 = 907039142 * k) : k = 1 ∨ k = 2 := by omega

/-- The exterior simple primes at most 2147483647 belong to these three cases. -/
theorem small_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hNo907 : 907039141 ∉ P)
    (hFloor : ∀ q ∈ P, q ∉ coreWith1289 → 1289301464 ≤ q)
    (hp : p ∈ P) (hpOut : p ∉ coreWith1289) (hHi : p ≤ 2147483647) :
    p = 1714871047 ∨ p = 2147477503 ∨ p = 2147483647 := by
  have hpLo := hFloor p hp hpOut
  have hpCore : p ∉ coreWith103 :=
    fun h => hpOut ((by decide : coreWith103 ⊆ coreWith1289) h)
  have hpPrime := (hP p hp).1
  have hpOdd := (hP p hp).2
  have hF := facts hP (supported_eleven (e := e)) E
  have h2 := two_dvd_succ (hpPrime.odd_of_ne_two hpOdd)
  have hSourceCut : ∀ c ∈ ({87093247, 77948683} : Finset ℕ),
      c ∈ targets ∧ (∀ r ∈ smallSources c, 2147483648 ≤ r) ∧
      2147483648 ≤ largeSourceBound c := by decide +kernel
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hc11' : c ∉ ({11} : Finset ℕ) := by simpa using hc11
    have hcHi := two_mul_le hc hc2 hpPrime hpOdd hcd
    have hcSet : c ∈ coreWith1289 := by
      by_contra hOut
      have hcP := hF.1 c hc hc2 hc11' p hp hcd
      have hcLo := hFloor c hcP hOut
      omega
    by_contra hcOut
    have hcCases : c = 1289301463 ∨ c = 959512447 ∨ c = 738197503 ∨ c = 453519571 ∨
        c ∈ ({87093247, 77948683} : Finset ℕ) := by
      simpa only [coreWith1289, coreWith959, coreWith738, coreWith453, coreWithTwo,
        Finset.mem_insert, Finset.mem_singleton, hcOut, or_false] using hcSet
    rcases hcCases with rfl | rfl | rfl | rfl | hcExtra
    · exact (by decide : ¬ 2 * 1289301463 ≤ 2147483648)
        (hcHi.trans (Nat.succ_le_succ hHi))
    · obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 959512447).mul_dvd_of_dvd_of_dvd h2 hcd
      change p + 1 = 1919024894 * k at hk
      have heq : p = 1919024893 :=
        single_cofactor ((Nat.succ_le_succ hHi).trans_lt (by decide)) hk
      exact Nat.not_prime_of_dvd_of_lt (by decide : 3593 ∣ 1919024893) (by decide)
        (by decide) (heq ▸ hpPrime)
    · obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 738197503).mul_dvd_of_dvd_of_dvd h2 hcd
      change p + 1 = 1476395006 * k at hk
      have heq : p = 1476395005 :=
        single_cofactor ((Nat.succ_le_succ hHi).trans_lt (by decide)) hk
      exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1476395005) (by decide)
        (by decide) (heq ▸ hpPrime)
    · obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 453519571).mul_dvd_of_dvd_of_dvd h2 hcd
      change p + 1 = 907039142 * k at hk
      have hkCases := double_cofactor_cases hHi hk
      rcases hkCases with rfl | rfl
      · have heq : p = 907039141 := Nat.succ.inj hk
        exact hNo907 (heq ▸ hp)
      · have heq : p = 1814078283 := Nat.succ.inj hk
        exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1814078283) (by decide)
          (by decide) (heq ▸ hpPrime)
    · have hcP : c ∈ P := by
        rcases Finset.mem_insert.mp hcExtra with rfl | h
        · exact h870
        · exact (Finset.mem_singleton.mp h).symm ▸ h779
      obtain ⟨hcT, hSrcSmall, hSrcLarge⟩ := hSourceCut c hcExtra
      obtain ⟨r, ⟨hr, hrd, hcase⟩, _⟩ :=
        unique_source_cases_of_balance hP E hm4 he4 hC hcP hcT
      have heq := hF.2.2.1 c hc hc2 hc11' p hp r hr hcd hrd
      have hrLo := hcase.elim (hSrcSmall r) (fun h => hSrcLarge.trans h)
      exact (not_le_of_gt (Nat.lt_succ_of_le hHi)) (heq.symm ▸ hrLo)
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
    have hChecked : ∀ r ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
        1289301464 ≤ r → r ≤ 1714871047 → r ≠ 1319329663 → r = 1714871047 := by decide
    exact hChecked p hmem hpLo hSmall hNo1319
  · right
    exact OMA.Erdos1052Z11SieveAfter1714871047.interval_cases_of_balance hP E hm4 he4 hC hp hpCore
      hFactors (Nat.lt_of_not_ge hSmall) (Nat.lt_succ_of_le hHi)

end OMA.Erdos1052Z11SieveAfter738197503And1289301463
