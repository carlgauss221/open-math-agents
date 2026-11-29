import Erdos1052Z11Source468421Sieve
import Erdos1052Z11Branch223Support
import Erdos1052Z11At166237Bounds
import Erdos1052Z11Source468421Seeds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source468421

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11Branch223Sieve (branchCore branch223_cutoffs_of_balance)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open private small_supported_dvd sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

private theorem pow11_supported {e : ℕ} (c : ℕ) (hc : c.Prime) (hd : c ∣ 11 ^ e) :
    c ∈ ({11} : Finset ℕ) :=
  Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))

/-- Bound every simple source of 468421 in the 862117 and 58321 configuration. -/
theorem source468421_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h5503 : 5503 ∈ P)
    (h862117 : 862117 ∈ P) (h58321 : 58321 ∈ P) (hp : p ∈ P)
    (hs : 468421 ∣ p + 1) :
    p = 20610523 ∨ (p = 118978933 ∧ 127 ∣ p + 1 ∧ 1397761 ∉ P) ∨ 1670389285 ≤ p := by
  by_cases hlo : 1670389285 ≤ p
  · exact Or.inr (Or.inr hlo)
  obtain ⟨F1, _, F3, _, _, _, F7, F8⟩ := facts hP (pow11_supported (e := e)) E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have h61 := F7 61 (by decide) (by decide) (by decide) h61d
  obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2 (by decide) hs
  change p + 1 = 936842 * k at hk
  have hklo : 0 < k := by omega
  have hkhi : k < 1783 := by omega
  have hdk : k ∣ p + 1 := ⟨936842, by omega⟩
  have hpCore : p ∉ branchCore := by
    intro hp'
    simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num at hs
  have avoids (q r : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hr : r ∈ P) (hsource : q ∣ r + 1) (hne : ¬ 468421 ∣ r + 1) :
      ¬ q ∣ k := by
    intro hd
    have heq := F3 q hq hq2 (by simpa using hq11) p hp r hr (hd.trans hdk) hsource
    exact hne (heq ▸ hs)
  have hdiv : k ∣ cofactorEnvelope := by
    refine small_supported_dvd hklo (hkhi.trans (by decide)) (by decide) (by decide) (by decide) ?_
    intro q hq hqk
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    by_cases hq11 : q = 11
    · exact Or.inr (Or.inl hq11)
    have hqd := hqk.trans hdk
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqC : q ∈ branchCore := by
      by_contra hno
      have hlarge := (branch223_cutoffs_of_balance hP hm he h223 E).1 q hqP hno
      exact (not_le_of_gt hkhi) (hlarge.trans (Nat.le_of_dvd hklo hqk))
    have hcases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
        q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 := by simpa [branchCore] using hqC
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hpCore (h3 p hp hqd ▸ (by decide : 5 ∈ branchCore))).elim
    · exact (h5 p hp hqd).elim
    · exact (avoids 7 223 (by decide) (by decide) (by decide) h223 (by decide) (by norm_num) hqk).elim
    · exact (avoids 31 61 (by decide) (by decide) (by decide) h61 (by decide) (by norm_num) hqk).elim
    · exact (avoids 43 5503 (by decide) (by decide) (by decide) h5503 (by norm_num) (by norm_num) hqk).elim
    · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hqd).elim
    · exact Or.inr (Or.inr (by decide))
    · exact (avoids 223 862117 (by decide) (by decide) (by decide) h862117
        (by norm_num) (by norm_num) hqk).elim
    · exact (avoids 241 58321 (by norm_num) (by decide) (by decide) h58321
        (by norm_num) (by norm_num) hqk).elim
    · exact (avoids 967 1933 (by norm_num) (by decide) (by decide) h1933
        (by norm_num) (by norm_num) hqk).elim
  rcases checked_source (hP p hp).1 hkhi hk hdiv with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨rfl, by norm_num, ?_⟩)
    intro h139
    exact (by decide : (118978933 : ℕ) ≠ 1397761)
      (F3 127 (by norm_num) (by decide) (by decide) 118978933 hp 1397761 h139
        (by norm_num) (by norm_num))

/-- With 13 absent, the simple source exists and satisfies the finite alternatives. -/
theorem unique_source468421_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h13 : 13 ∉ P) (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h5503 : 5503 ∈ P)
    (h862117 : 862117 ∈ P) (h58321 : 58321 ∈ P) (h468421 : 468421 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 468421 ∣ p + 1 ∧
      (p = 20610523 ∨ (p = 118978933 ∧ 127 ∣ p + 1 ∧ 1397761 ∉ P) ∨ 1670389285 ≤ p) := by
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := source468421_exists_unique_of_balance hP hm he E h13 h468421
  refine ⟨p, ⟨hp, hd, source468421_cases_of_balance hP hm he E h223 h1933 h5503
    h862117 h58321 hp hd⟩, ?_⟩
  intro r hr
  exact hu r ⟨hr.1, hr.2.1⟩

/-- The unique source and the two small alternatives, directly on n. -/
theorem unique_source468421 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (h13 : ¬ 13 ∣ n) (h223 : 223 ∣ n) (h1933 : 1933 ∣ n) (h5503 : 5503 ∣ n)
    (h862117 : 862117 ∣ n) (h58321 : 58321 ∣ n) (h468421 : 468421 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 468421 ∣ p + 1 ∧
      (p = 20610523 ∨ (p = 118978933 ∧ 127 ∣ p + 1 ∧ ¬ 1397761 ∣ n) ∨ 1670389285 ≤ p) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hppf {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n := Nat.dvd_of_mem_primeFactors (hppf hp)
  have hval {p : ℕ} (hp : p ∈ P) : n.factorization p = 1 :=
    hs p (hppf hp) (hP p hp).2 (by simpa using (Finset.mem_filter.mp hp).2)
  obtain ⟨p, hp, hu⟩ := unique_source468421_of_balance hP hm he E
    (fun hp => h13 (hpd hp))
    (hmem (by norm_num) (by decide) (by decide) h223)
    (hmem (by norm_num) (by decide) (by decide) h1933)
    (hmem (by norm_num) (by decide) (by decide) h5503)
    (hmem (by norm_num) (by decide) (by decide) h862117)
    (hmem (by norm_num) (by decide) (by decide) h58321)
    (hmem (by norm_num) (by decide) (by decide) h468421)
  refine ⟨p, ⟨(hP p hp.1).1, hpd hp.1, hval hp.1, hp.2.1, ?_⟩, ?_⟩
  · rcases hp.2.2 with h1 | ⟨h2, h127, hn⟩ | hlo
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2, h127, fun hs => hn
        (hmem (by norm_num) (by decide) (by decide) hs)⟩)
    · exact Or.inr (Or.inr hlo)
  · intro r hr
    have hr2 : r ≠ 2 := fun h => (by norm_num : ¬ 468421 ∣ (2 + 1 : ℕ)) (h ▸ hr.2.2.2.1)
    have hr11 : r ≠ 11 := fun h => (by norm_num : ¬ 468421 ∣ (11 + 1 : ℕ)) (h ▸ hr.2.2.2.1)
    refine hu r ⟨hmem hr.1 hr2 hr11 hr.2.1, hr.2.2.2.1, ?_⟩
    rcases hr.2.2.2.2 with h1 | ⟨h2, h127, hn⟩ | hlo
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2, h127, fun hmem139 => hn (hpd hmem139)⟩)
    · exact Or.inr (Or.inr hlo)

end OMA.Erdos1052Z11Source468421
