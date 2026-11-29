import Erdos1052Z11Source131071Sieve
import Erdos1052Z11Branch223Support
import Erdos1052Z11At166237Bounds
import Mathlib.FieldTheory.Finite.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source131071

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11Branch223Sieve (branchCore branch223_cutoffs_of_balance)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open private small_supported_dvd sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

private theorem no_even_seed (b : ℕ) {t : ℕ} (hprime : (131071 : ℕ).Prime) (ht : t % 4 = 2) :
    ¬ 131071 ∣ b ^ t + 1 := by
  have h0ne : (0 : ZMod 131071) ≠ -1 := by decide
  have h1ne : (1 : ZMod 131071) ≠ -1 := by decide
  let _ : Fact (Nat.Prime 131071) := ⟨hprime⟩
  intro hd
  have hcast := (ZMod.natCast_eq_zero_iff (b ^ t + 1) 131071).mpr hd
  have hzero : (b : ZMod 131071) ^ t + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hcast
  have hneg : (b : ZMod 131071) ^ t = -1 := eq_neg_of_add_eq_zero_left hzero
  have hb : (b : ZMod 131071) ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow (by omega : t ≠ 0)] at hneg
    exact h0ne hneg
  have hfermat : (b : ZMod 131071) ^ 131070 = 1 := ZMod.pow_card_sub_one_eq_one hb
  have hpow := congrArg (fun x : ZMod 131071 => x ^ 65535) hneg
  change ((b : ZMod 131071) ^ t) ^ 65535 = (-1 : ZMod 131071) ^ 65535 at hpow
  rw [← pow_mul, show t * 65535 = 131070 * (t / 2) by omega, pow_mul, hfermat, one_pow,
    (by decide : Odd (65535 : ℕ)).neg_one_pow] at hpow
  exact h1ne hpow

private theorem pow11_supported {e : ℕ} (c : ℕ) (hc : c.Prime) (hd : c ∣ 11 ^ e) :
    c ∈ ({11} : Finset ℕ) :=
  Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))

/-- Bound every simple source of 131071 in the 862117 and 58321 configuration. -/
theorem source131071_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h5503 : 5503 ∈ P)
    (h862117 : 862117 ∈ P) (h58321 : 58321 ∈ P) (hp : p ∈ P)
    (hs : 131071 ∣ p + 1) :
    p = 4194271 ∨ (p = 33292033 ∧ 127 ∣ p + 1 ∧ 1397761 ∉ P) ∨
      p = 67108351 ∨ 467399185 ≤ p := by
  by_cases hlo : 467399185 ≤ p
  · exact Or.inr (Or.inr (Or.inr hlo))
  obtain ⟨F1, _, F3, _, _, _, F7, F8⟩ := facts hP (pow11_supported (e := e)) E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have h61 := F7 61 (by decide) (by decide) (by decide) h61d
  obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2 (by decide) hs
  change p + 1 = 262142 * k at hk
  have hklo : 0 < k := by omega
  have hkhi : k < 1783 := by omega
  have hdk : k ∣ p + 1 := ⟨262142, by omega⟩
  have hpCore : p ∉ branchCore := by
    intro hp'
    simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num at hs
  have avoids (q r : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hr : r ∈ P) (hsource : q ∣ r + 1) (hne : ¬ 131071 ∣ r + 1) :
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
  rcases checked_source (hP p hp).1 hkhi hk hdiv with rfl | rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨rfl, by norm_num, ?_⟩)
    intro h139
    exact (by decide : (33292033 : ℕ) ≠ 1397761)
      (F3 127 (by norm_num) (by decide) (by decide) 33292033 hp 1397761 h139
        (by norm_num) (by norm_num))
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- Both even seed exponents avoid 131071, so its simple source exists and is unique. -/
theorem unique_source131071_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h5503 : 5503 ∈ P)
    (h862117 : 862117 ∈ P) (h58321 : 58321 ∈ P) (h131071 : 131071 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 131071 ∣ p + 1 ∧
      (p = 4194271 ∨ (p = 33292033 ∧ 127 ∣ p + 1 ∧ 1397761 ∉ P) ∨
        p = 67108351 ∨ 467399185 ≤ p) := by
  have hprime := (hP 131071 h131071).1
  have hsource : 131071 ∣ ∏ p ∈ P, (p + 1) := by
    have hd : 131071 ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
      rw [E]
      exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) h131071).mul_left _
    rcases hprime.dvd_mul.mp hd with hseed | hp
    · rcases hprime.dvd_mul.mp hseed with h2 | h11
      · exact (no_even_seed 2 hprime hm h2).elim
      · exact (no_even_seed 11 hprime he (by simpa [Nat.add_comm] using h11)).elim
    · exact hp
  obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hsource
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP (pow11_supported (e := e)) E
  refine ⟨p, ⟨hp, hpd, source131071_cases_of_balance hP hm he E h223 h1933 h5503
    h862117 h58321 hp hpd⟩, ?_⟩
  intro r hr
  exact F3 131071 hprime (by decide) (by decide) r hr.1 p hp hr.2.1 hpd

/-- The unique source and the three small alternatives, directly on n. -/
theorem unique_source131071 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (h223 : 223 ∣ n) (h1933 : 1933 ∣ n) (h5503 : 5503 ∣ n)
    (h862117 : 862117 ∣ n) (h58321 : 58321 ∣ n) (h131071 : 131071 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 131071 ∣ p + 1 ∧
      (p = 4194271 ∨ (p = 33292033 ∧ 127 ∣ p + 1 ∧ ¬ 1397761 ∣ n) ∨
        p = 67108351 ∨ 467399185 ≤ p) := by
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
  obtain ⟨p, hp, hu⟩ := unique_source131071_of_balance hP hm he E
    (hmem (by norm_num) (by decide) (by decide) h223)
    (hmem (by norm_num) (by decide) (by decide) h1933)
    (hmem (by norm_num) (by decide) (by decide) h5503)
    (hmem (by norm_num) (by decide) (by decide) h862117)
    (hmem (by norm_num) (by decide) (by decide) h58321)
    (hmem (by norm_num) (by decide) (by decide) h131071)
  refine ⟨p, ⟨(hP p hp.1).1, hpd hp.1, hval hp.1, hp.2.1, ?_⟩, ?_⟩
  · rcases hp.2.2 with h1 | ⟨h2, h127, hn⟩ | h3 | hlo
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2, h127, fun hs => hn
        (hmem (by norm_num) (by decide) (by decide) hs)⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr hlo))
  · intro r hr
    have hr2 : r ≠ 2 := fun h => (by norm_num : ¬ 131071 ∣ (2 + 1 : ℕ)) (h ▸ hr.2.2.2.1)
    have hr11 : r ≠ 11 := fun h => (by norm_num : ¬ 131071 ∣ (11 + 1 : ℕ)) (h ▸ hr.2.2.2.1)
    refine hu r ⟨hmem hr.1 hr2 hr11 hr.2.1, hr.2.2.2.1, ?_⟩
    rcases hr.2.2.2.2 with h1 | ⟨h2, h127, hn⟩ | h3 | hlo
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2, h127, fun hmem139 => hn (hpd hmem139)⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr hlo))

end OMA.Erdos1052Z11Source131071
