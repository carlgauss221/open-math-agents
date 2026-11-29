import Erdos1052H2Z41ExcludeOnly45979404571

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources

private def coreWithBoth : Finset ℕ := coreWith5502883387And1420485343 true true

/-- The five sources with a smooth small multiplier in this core. -/
def deepTargetPrime : Fin 5 → ℕ := ![2096893, 1420485343, 5502883387, 28194111487, 45979404571]

def deepMultiplierCutoff : Fin 5 → ℕ := ![16777183, 16384, 1024, 1681, 1024]

private def rejectedSmallSources : Finset ℕ := {343890451, 11005766773, 176092268383}

private def rowDivisors (a i : ℕ) : Array ℕ :=
  match a, i with
  | 0, 0 => #[5, 3, 5, 3, 5]
  | 0, 1 => #[3, 0, 3, 131, 3]
  | 0, 2 => #[7, 3, 7, 3, 7]
  | 0, 3 => #[3, 103, 3, 11]
  | 0, 4 => #[5, 3, 5, 3]
  | 0, 5 => #[3, 13, 3, 23]
  | 0, 6 => #[13, 3, 11, 3]
  | 0, 7 => #[3, 73, 3, 443]
  | 0, 8 => #[5, 3, 5]
  | 0, 9 => #[3, 11, 3]
  | 0, 10 => #[21407, 3, 37]
  | 0, 11 => #[3, 19, 3]
  | 0, 12 => #[5, 3, 5]
  | 0, 13 => #[3, 52301, 3]
  | 0, 14 => #[7, 3]
  | 0, 15 => #[3, 593573]
  | 0, 16 => #[5, 3]
  | 0, 17 => #[3, 13]
  | 0, 18 => #[13, 3]
  | 0, 19 => #[3]
  | 0, 20 => #[5]
  | 0, 21 => #[3]
  | 0, 22 => #[11]
  | 0, 23 => #[3]
  | 1, 0 => #[5, 3, 5]
  | 1, 1 => #[3, 163, 3]
  | 1, 2 => #[79, 3, 11]
  | 1, 3 => #[3, 277, 3]
  | 1, 4 => #[5, 3]
  | 1, 5 => #[3, 11]
  | 1, 6 => #[7, 3]
  | 1, 7 => #[3, 311]
  | 1, 8 => #[5, 3]
  | 1, 9 => #[3]
  | 1, 10 => #[71]
  | 1, 11 => #[3]
  | 1, 12 => #[5]
  | 1, 13 => #[3]
  | 2, 0 => #[0, 3]
  | 2, 1 => #[3, 19]
  | 2, 2 => #[5, 3]
  | 2, 3 => #[3, 61]
  | 2, 4 => #[0, 3]
  | 2, 5 => #[3]
  | 2, 6 => #[5]
  | 2, 7 => #[3]
  | 2, 8 => #[7]
  | 2, 9 => #[3]
  | 3, 0 => #[33563, 3]
  | 3, 1 => #[3, 103]
  | 3, 2 => #[5, 3]
  | 3, 3 => #[3, 7]
  | 3, 4 => #[241, 3]
  | 3, 5 => #[3, 29]
  | 3, 6 => #[5]
  | 3, 7 => #[3]
  | 3, 8 => #[37]
  | 3, 9 => #[3]
  | 3, 10 => #[5]
  | 4, 0 => #[1091, 3]
  | 4, 1 => #[3, 21179]
  | 4, 2 => #[19, 3]
  | 4, 3 => #[3, 5]
  | 4, 4 => #[7, 3]
  | 4, 5 => #[3]
  | 4, 6 => #[17]
  | 4, 7 => #[3]
  | 4, 8 => #[31]
  | 4, 9 => #[3]
  | _, _ => #[]
private def checkedCell (a : Fin 5) (i : Fin 24) (j : Fin 5) : Bool :=
  let t := 2 ^ (i : ℕ) * 41 ^ (j : ℕ)
  let p := 2 * deepTargetPrime a * t - 1
  let d := (rowDivisors a i).getD j 0
  if t < deepMultiplierCutoff a ∧ p ∉ rejectedSmallSources then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_rows (a : Fin 5) (i : Fin 24) :
    (List.finRange 5).all (fun j => checkedCell a i j) = true := by
  fin_cases a <;> fin_cases i <;> rfl

private theorem prime_in_table (a : Fin 5) (i : Fin 24) (j : Fin 5) {p t : ℕ}
    (hform : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) = t) (ht : t < deepMultiplierCutoff a)
    (hpEq : p = 2 * deepTargetPrime a * t - 1) (hp : p.Prime) :
    p ∈ rejectedSmallSources := by
  by_contra hn
  have h := (List.all_eq_true.mp (checked_rows a i)) j (by simp)
  have hband : t < deepMultiplierCutoff a ∧ p ∉ rejectedSmallSources := ⟨ht, hn⟩
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors a i).getD j 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, hform, ← hpEq, if_pos hband] using h
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp

private theorem outside_core_bound {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWithBoth ⊆ P)
    (hp : p ∈ P) (hout : p ∉ coreWithBoth) : 1000000000000 ≤ p :=
  additional_prime_bound_with_5502883387_and_1420485343 true true hP E hm4 hCore
    (fun h => by cases h) (fun h => by cases h) hp hout

set_option maxHeartbeats 1200000 in
theorem supplier_lower_bound_with_both_deep_sources {m e p : ℕ} {P : Finset ℕ} (a : Fin 5)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWithBoth ⊆ P)
    (hp : p ∈ P) (hd : deepTargetPrime a ∣ p + 1) :
    2 * deepTargetPrime a * deepMultiplierCutoff a - 1 ≤ p := by
  by_contra! hsmall
  have hNo : ∀ r ∈ coreWithBoth, ¬ deepTargetPrime a ∣ r + 1 := by fin_cases a <;> decide
  have hOut : p ∉ coreWithBoth := fun h => hNo p h hd
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2
    (by fin_cases a <;> decide) hd
  have htSmall : t < deepMultiplierCutoff a := by fin_cases a <;> norm_num [deepTargetPrime, deepMultiplierCutoff] at * <;> omega
  have hCap : deepMultiplierCutoff a ≤ 16777183 := by fin_cases a <;> decide
  have hCut (r : ℕ) (hr : r ∈ P) (hout : r ∉ coreWithBoth) : 16777183 ≤ r :=
    (by decide : 16777183 ≤ 1000000000000).trans (outside_core_bound hP E hm4 hCore hr hout)
  have hClass : ∀ r ∈ coreWithBoth, r < 16777183 →
      r ∈ ({2096893} : Finset ℕ) ∨ r = 5 ∨ ∃ u ∈ coreWithBoth, r ∣ u + 1 := by decide
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hOut ht htpos (htSmall.trans_le hCap)
  have hDnil : D = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have heq := Finset.mem_singleton.mp (hD hr)
    subst r
    have hdD : 2096893 ∣ t := by rw [hform]; exact (Finset.dvd_prod_of_mem (fun r => r) hr).mul_left _
    have hAlt : deepTargetPrime a = 2096893 ∨ deepMultiplierCutoff a ≤ 2096893 := by fin_cases a <;> decide
    rcases hAlt with hq | hb
    · have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
        fun c hc hd => Finset.mem_singleton.mpr
          ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
      obtain ⟨_, _, _, _, _, F6, _, _⟩ := facts hP hK E
      obtain ⟨k, hk⟩ := hdD
      have hs : 2096893 * 2096893 ∣ p + 1 := ⟨2*k, by rw [ht, hq, hk]; ring⟩
      exact F6 2096893 (hP _ (hCore (by decide))).1 (by decide) (by decide) p hp hs
    · exact (not_le_of_gt (htSmall.trans_le hb)) (Nat.le_of_dvd htpos hdD)
  have hform' : 2 ^ i * 41 ^ j = t := by simpa [hDnil] using hform.symm
  have hshape : 2 ^ i * 41 ^ j < 16777183 := hform' ▸ htSmall.trans_le hCap
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 24) (l := 5) hshape (by decide) (by decide)
  have heq : p = 2 * deepTargetPrime a * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  have hcases := prime_in_table a ⟨i, hi⟩ ⟨j, hj⟩ hform' htSmall heq (hP p hp).1
  have hne : ∀ u ∈ rejectedSmallSources, u ∉ coreWithBoth := by decide
  have hupper : ∀ u ∈ rejectedSmallSources, u < 1000000000000 := by decide
  exact (not_le_of_gt (hupper p hcases)) (outside_core_bound hP E hm4 hCore hp (hne p hcases))

theorem supplier_bound_16777183_with_both_deep_sources {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWithBoth ⊆ P)
    (hp : p ∈ P) (hd : 16777183 ∣ p + 1) : 3609912911743 ≤ p := by
  have hOld := (show coreWith131071 ⊆ coreWithBoth by decide).trans hCore
  rcases supplier_gap_16777183_with_1048447 hP E hm4 hOld (hCore (by decide)) hp hd with ha | ⟨hb, hdiv⟩ | hc
  · have hb := outside_core_bound hP E hm4 hCore (ha ▸ hp) (by decide : 2751458011 ∉ coreWithBoth)
    omega
  · have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
      fun c hc hd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    have heq := F3 3361 (hP _ (hCore (by decide))).1 (by decide) (by decide) p hp
      28194111487 (hCore (by decide)) hdiv (by decide)
    omega
  · exact hc

end OMA.Erdos1052Z41With26407
