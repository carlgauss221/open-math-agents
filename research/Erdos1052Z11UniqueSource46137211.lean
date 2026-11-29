import Erdos1052Z11NextUpperAfter7496191
import Erdos1052Z11WideSource46137211At493567Third
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11UniqueSource46137211

open scoped BigOperators
open OMA.Erdos1052Z11NextUpperAfter7496191 (coreWith749)
open OMA.Erdos1052Z11WideSource46137211At493567Third (assigned_source46137211_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private small_mem_previous_core from Erdos1052Z11RefinedSourcesAt493567Third
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 600000

private theorem no_even_seed_of_mod_four {q a t : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    (hEven : t % 2 = 0) : ¬ q ∣ a ^ t + 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hNe : (-1 : ZMod q) ≠ 1 := by
    intro heq
    have htwo : (1 : ZMod q) + 1 = 0 :=
      (congrArg (fun z : ZMod q => z + 1) heq.symm).trans (neg_add_cancel 1)
    rw [one_add_one_eq_two] at htwo
    have hdiv := (ZMod.natCast_eq_zero_iff 2 q).mp htwo
    have hqgt : 2 < q := by omega
    exact (not_le_of_gt hqgt) (Nat.le_of_dvd (by decide) hdiv)
  intro hd
  obtain ⟨k, ht⟩ : ∃ k : ℕ, t = k * 2 := ⟨t / 2, by omega⟩
  let b := (a : ZMod q) ^ k
  have hz := (ZMod.natCast_eq_zero_iff (a ^ t + 1) q).mpr hd
  have hs : (a : ZMod q) ^ t + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hz
  have hsq : b ^ 2 = -1 := by
    rw [ht, pow_mul] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hb : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hsq
    exact one_ne_zero (neg_eq_zero.mp hsq.symm)
  have horder := ZMod.orderOf_dvd_card_sub_one hb
  have hfull := orderOf_dvd_iff_pow_eq_one.mp horder
  have hqOrd : q - 1 = 2 * ((q - 1) / 2) := by omega
  have hOdd : Odd ((q - 1) / 2) := Nat.odd_iff.mpr (by omega)
  rw [hqOrd, pow_mul, hsq, hOdd.neg_pow, one_pow] at hfull
  exact hNe hfull

/-- The two even exponents cannot produce 46137211, so it has a unique simple source. -/
theorem unique_source_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (h461 : 46137211 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 46137211 ∣ p + 1 := by
  have hqPrime := (hP 46137211 h461).1
  have hb : ¬ 46137211 ∣ 2 ^ m + 1 :=
    no_even_seed_of_mod_four hqPrime (by decide) (by omega)
  have hr : ¬ 46137211 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm]
    exact no_even_seed_of_mod_four hqPrime (by decide) (by omega)
  have hd : 46137211 ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) h461).mul_left _
  have hd' := (hqPrime.dvd_mul.mp hd).resolve_left
    (fun h => (hqPrime.dvd_mul.mp h).elim hb hr)
  obtain ⟨p, hp, hs⟩ := (hqPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hd'
  refine ⟨p, ⟨hp, hs⟩, ?_⟩
  intro q hq
  exact (facts hP (supported_eleven (e := e)) E).2.2.1 46137211 hqPrime (by decide)
    (by decide) q hq.1 p hp hq.2 hs

/-- Under the 493567 third-prime conditions, every simple source below the
far cutoff has the value 92274421. -/
theorem source_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith749 ⊆ P)
    (hThird : ∀ q ∈ P, q ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core →
      q ≠ 228223 → 493567 ≤ q)
    (h461 : 46137211 ∈ P) (hp : p ∈ P) (hpd : 46137211 ∣ p + 1) :
    p = 92274421 ∨ 94489008127 ≤ p := by
  by_cases hFar : 94489008127 ≤ p
  · exact Or.inr hFar
  have hqPrime := (hP 46137211 h461).1
  have hlt : p < 94489008127 := lt_of_not_ge hFar
  obtain ⟨F1, _, F3, _, _, _, _, F8⟩ := facts hP (supported_eleven (e := e)) E
  obtain ⟨_, _, h5, _⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  have hd2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 46137211) hd2 hpd
  have hkPos : 0 < k := Nat.pos_of_ne_zero (fun hk0 =>
    Nat.succ_ne_zero p (hk.trans (by simp [hk0])))
  have hkLt : k < 1024 := by
    by_contra! h
    have hMul : 94489008128 ≤ (2 * 46137211) * k := Nat.mul_le_mul_left (2 * 46137211) h
    rw [← hk] at hMul
    exact (not_le_of_gt hlt) (Nat.le_of_succ_le_succ hMul)
  have hmin (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ∉ ({11} : Finset ℕ))
      (hqd : q ∣ p + 1) : 46137211 ≤ q := by
    by_contra! hqLt
    have hqMul : q ∣ (2 * 46137211) * k := hk ▸ hqd
    have hqNoMul : ¬ q ∣ 2 * 46137211 := by
      intro hn
      rcases hq.dvd_mul.mp hn with hn | hn
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hn)
      · exact (ne_of_lt hqLt) ((Nat.prime_dvd_prime_iff_eq hq hqPrime).mp hn)
    have hqk := (hq.dvd_mul.mp hqMul).resolve_left hqNoMul
    have hqSmall := (Nat.le_of_dvd hkPos hqk).trans_lt hkLt
    have hqP := F1 q hq hq2 hq11 p hp hqd
    have hqC := small_mem_previous_core hThird hqP (hqSmall.trans (by decide))
    have hallowed : ∀ q ∈ OMA.Erdos1052Z11Without240283.core, q < 1024 →
        q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨ q = 127 ∨
          q = 223 ∨ q = 241 ∨ q = 967 := by decide
    have used (r : ℕ) (hr : r ∈ coreWith749) (hrd : q ∣ r + 1)
        (hrNo : ¬ 46137211 ∣ r + 1) : False :=
      hrNo (F3 q hq hq2 hq11 p hp r (hC hr) hqd hrd ▸ hpd)
    rcases hallowed q hqC hqSmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact used 5 (by decide) (by decide) (by decide)
    · exact h5 p hp hqd
    · exact used 223 (by decide) (by decide) (by decide)
    · exact used 61 (by decide) (by decide) (by decide)
    · exact used 30271 (by decide) (by decide) (by decide)
    · exact F8 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hqd
    · exact used 2704591 (by decide) (by decide) (by decide)
    · exact used 1783 (by decide) (by decide) (by decide)
    · exact used 493567 (by decide) (by decide) (by decide)
    · exact used 1933 (by decide) (by decide) (by decide)
  exact assigned_source46137211_cases (hP p hp).1 (hP p hp).2 hpd hmin

/-- The source of 46137211 is unique and either 92274421 or at least 94489008127. -/
theorem unique_source_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith749 ⊆ P)
    (hThird : ∀ q ∈ P, q ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core →
      q ≠ 228223 → 493567 ≤ q)
    (h461 : 46137211 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 46137211 ∣ p + 1 ∧ (p = 92274421 ∨ 94489008127 ≤ p) := by
  obtain ⟨p, ⟨hp, hpd⟩, hu⟩ := unique_source_of_balance hP E hm4 he4 h461
  refine ⟨p, ⟨hp, hpd, source_cases_of_balance hP E hm4 he4 hC hThird h461 hp hpd⟩, ?_⟩
  intro q hq
  exact hu q ⟨hq.1, hq.2.1⟩

end OMA.Erdos1052Z11UniqueSource46137211
