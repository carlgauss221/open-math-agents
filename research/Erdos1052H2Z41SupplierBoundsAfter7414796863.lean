import Erdos1052H2Z41Exclude11005766773After1762131967

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources

/-- The core after the required prime 7414796863. -/
def coreWith7414796863 : Finset ℕ := insert 7414796863 coreWith1762131967

def sourceTargetAfter741 : Fin 8 → ℕ := ![166783, 2096893, 1762131967, 7414796863, 26407, 45979404571, 55379492863, 2096893]
def sourceMultiplierCutoffAfter741 : Fin 8 → ℕ := ![1048576, 131072, 256, 1024, 16777216, 1024, 1024, 1048576]

private def oddFactors : Finset ℕ := {26407, 166783, 2096893, 16777183}
private def cofactor : Fin 5 → ℕ := ![1, 26407, 166783, 2096893, 16777183]

private theorem cofactor_complete : ∀ D ∈ oddFactors.powerset, ∏ r ∈ D, r < 16777216 →
    ∃ a : Fin 5, cofactor a = ∏ r ∈ D, r := by decide

private def rowDivisors (a i : ℕ) : Array ℕ :=
  match a, i with
  | 0, 2 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 0, 3 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13]
  | 0, 4 => #[0, 13]
  | 0, 5 => #[0, 3]
  | 0, 7 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 0, 8 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 0, 9 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 0, 13 => #[0, 0, 0, 0, 0, 137]
  | 0, 14 => #[0, 0, 0, 0, 0, 3]
  | 0, 18 => #[13]
  | 0, 19 => #[3]
  | 1, 0 => #[0, 397, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 1, 1 => #[0, 3]
  | 1, 2 => #[0, 17]
  | 1, 4 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 1, 5 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 1, 6 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11]
  | 1, 9 => #[0, 0, 0, 0, 0, 11]
  | 1, 10 => #[0, 0, 0, 0, 0, 3]
  | 1, 11 => #[0, 0, 0, 0, 0, 19]
  | 1, 14 => #[7]
  | 1, 15 => #[3]
  | 1, 16 => #[5]
  | 2, 0 => #[0, 0, 0, 0, 0, 3]
  | 2, 1 => #[0, 0, 0, 0, 0, 23]
  | 2, 2 => #[0, 0, 0, 0, 0, 3]
  | 2, 5 => #[3]
  | 2, 6 => #[5]
  | 2, 7 => #[3]
  | 3, 0 => #[0, 0, 0, 0, 0, 3]
  | 3, 1 => #[0, 0, 0, 0, 0, 7]
  | 3, 2 => #[0, 0, 0, 0, 0, 3]
  | 3, 3 => #[3, 0, 0, 0, 0, 89]
  | 3, 4 => #[5, 0, 0, 0, 0, 3]
  | 3, 5 => #[3]
  | 3, 6 => #[13]
  | 3, 7 => #[3]
  | 3, 8 => #[5]
  | 3, 9 => #[3]
  | 4, 0 => #[0, 0, 0, 397, 79, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11]
  | 4, 1 => #[0, 0, 0, 3, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 4, 2 => #[0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 4, 3 => #[0, 0, 3, 3]
  | 4, 4 => #[0, 0, 13]
  | 4, 5 => #[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163]
  | 4, 6 => #[0, 0, 283, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 4, 7 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17]
  | 4, 10 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 4, 11 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 4, 12 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23]
  | 4, 13 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 4, 15 => #[0, 0, 0, 0, 0, 7]
  | 4, 16 => #[0, 0, 0, 0, 0, 3]
  | 4, 17 => #[0, 0, 0, 0, 0, 599]
  | 4, 18 => #[0, 0, 0, 0, 0, 3]
  | 4, 21 => #[3]
  | 4, 22 => #[5]
  | 4, 23 => #[3]
  | 5, 0 => #[1091, 0, 0, 0, 0, 3]
  | 5, 1 => #[3, 0, 0, 0, 0, 21179]
  | 5, 2 => #[19, 0, 0, 0, 0, 3]
  | 5, 3 => #[3, 0, 0, 0, 0, 5]
  | 5, 4 => #[7, 0, 0, 0, 0, 3]
  | 5, 5 => #[3]
  | 5, 6 => #[17]
  | 5, 7 => #[3]
  | 5, 8 => #[31]
  | 5, 9 => #[3]
  | 6, 0 => #[5, 0, 0, 0, 0, 3]
  | 6, 1 => #[3, 0, 0, 0, 0, 107]
  | 6, 2 => #[227, 0, 0, 0, 0, 3]
  | 6, 3 => #[3, 0, 0, 0, 0, 349]
  | 6, 4 => #[5, 0, 0, 0, 0, 3]
  | 6, 5 => #[3]
  | 6, 6 => #[13]
  | 6, 7 => #[3]
  | 6, 8 => #[5]
  | 6, 9 => #[3]
  | 7, 0 => #[0, 397, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 7, 1 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131]
  | 7, 2 => #[0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 7, 3 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11]
  | 7, 4 => #[0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 7, 5 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 7, 6 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11]
  | 7, 7 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 7, 8 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 7, 9 => #[0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 3]
  | 7, 10 => #[0, 0, 0, 0, 0, 3]
  | 7, 11 => #[0, 0, 0, 0, 0, 19]
  | 7, 12 => #[0, 0, 0, 0, 0, 3]
  | 7, 13 => #[0, 0, 0, 0, 0, 52301]
  | 7, 14 => #[7, 0, 0, 0, 0, 3]
  | 7, 15 => #[3]
  | 7, 16 => #[5]
  | 7, 17 => #[3]
  | 7, 18 => #[13]
  | 7, 19 => #[3]
  | _, _ => #[]

private def checkedCell (a : Fin 8) (i : Fin 24) (j : Fin 5) (b : Fin 5) : Bool :=
  let q := sourceTargetAfter741 a
  let t := 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactor b
  let p := 2 * q * t - 1
  let d := (rowDivisors a i).getD ((j : ℕ) * 5 + (b : ℕ)) 0
  if t < sourceMultiplierCutoffAfter741 a ∧ ¬ q ∣ t ∧ (a = 7 → ¬ 166783 ∣ t) ∧ 60000000000 ≤ p then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (a : Fin 8) (i : Fin 24) : Bool :=
  (List.finRange 5).all (fun j => (List.finRange 5).all (checkedCell a i j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem checked_rows (a : Fin 8) : (List.finRange 24).all (checkedRow a) = true := by
  fin_cases a <;> decide

private theorem no_prime_in_table (a : Fin 8) (i : Fin 24) (j : Fin 5) (b : Fin 5) {p t : ℕ}
    (hform : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactor b = t)
    (ht : t < sourceMultiplierCutoffAfter741 a) (htq : ¬ sourceTargetAfter741 a ∣ t)
    (hBlock : a = 7 → ¬ 166783 ∣ t)
    (hlo : 60000000000 ≤ p) (hpEq : p = 2 * sourceTargetAfter741 a * t - 1)
    (hp : p.Prime) : False := by
  have hRow := (List.all_eq_true.mp (checked_rows a)) i (by simp)
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp hRow) j (by simp))) b (by simp)
  have hband := And.intro ht (And.intro htq (And.intro hBlock hlo))
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors a i).getD ((j : ℕ) * 5 + (b : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, hform, ← hpEq, if_pos hband] using h
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp

private theorem target_odd (a : Fin 8) : ¬ 2 ∣ sourceTargetAfter741 a := by
  fin_cases a <;> decide

private theorem target_ne_41 (a : Fin 8) : sourceTargetAfter741 a ∉ ({41} : Finset ℕ) := by
  fin_cases a <;> decide

private theorem multiplier_le (a : Fin 8) : sourceMultiplierCutoffAfter741 a ≤ 16777216 := by
  fin_cases a <;> decide

set_option maxHeartbeats 2000000 in
/-- Any source above the small-prime cutoff of the listed targets
satisfies the corresponding strengthened lower bound. -/
theorem supplier_lower_bound_after_7414796863 {m e p : ℕ} {P : Finset ℕ}
    (a : Fin 8) (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : coreWith7414796863 ⊆ P)
    (hq : sourceTargetAfter741 a ∈ P) (hExtra : a = 7 → 45979404571 ∈ P)
    (hp : p ∈ P) (hlo : 60000000000 ≤ p) (hd : sourceTargetAfter741 a ∣ p + 1) :
    2 * sourceTargetAfter741 a * sourceMultiplierCutoffAfter741 a - 1 ≤ p := by
  by_contra! hlarge
  let q := sourceTargetAfter741 a
  have hOld : coreWith1762131967 ⊆ P := fun _ h => hCore (Finset.mem_insert_of_mem h)
  have hout : p ∉ coreWith7414796863 := by
    have hsmall : ∀ r ∈ coreWith7414796863, r < 60000000000 := by decide
    exact fun h => (not_lt_of_ge hlo) (hsmall p h)
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (target_odd a) hd
  have htSmall : t < sourceMultiplierCutoffAfter741 a := by
    fin_cases a <;> dsimp [sourceTargetAfter741, sourceMultiplierCutoffAfter741] at ht hlarge ⊢ <;>
      clear * - ht hlarge <;> omega
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hBlock : a = 7 → ¬ 166783 ∣ t := by
    intro ha hd'
    have hdp : 166783 ∣ p + 1 := by rw [ht]; exact hd'.mul_left _
    have heq := F3 166783 (hP _ (hCore (by decide))).1 (by decide) (by decide)
      p hp 45979404571 (hExtra ha) hdp (by decide)
    omega
  have htq : ¬ q ∣ t := by
    intro hD
    apply F6 q (hP q hq).1 (hP q hq).2 (target_ne_41 a) p hp
    rw [ht, show 2 * q * t = 2 * (q * t) by ring]
    exact (mul_dvd_mul (dvd_refl q) hD).mul_left 2
  have hCut (r : ℕ) (hr : r ∈ P) (hOut : r ∉ coreWith7414796863) : 16777216 ≤ r :=
    (by decide : 16777216 ≤ 5084654311).trans
      (simple_prime_cutoff_after_1762131967 hP E hOld hr (fun h => hOut (Finset.mem_insert_of_mem h)))
  have hClass : ∀ r ∈ coreWith7414796863, r < 16777216 →
      r ∈ oddFactors ∨ r = 5 ∨ ∃ u ∈ coreWith7414796863, r ∣ u + 1 := by decide
  have htSmall' : t < 16777216 := htSmall.trans_le (multiplier_le a)
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hout ht htpos htSmall'
  have hDpos : 0 < ∏ r ∈ D, r := by
    apply Finset.prod_pos
    intro r hr
    have h := hD hr
    simp only [oddFactors, Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hDlt : ∏ r ∈ D, r < 16777216 :=
    (hform.symm ▸ Nat.le_mul_of_pos_left (∏ r ∈ D, r) (by positivity : 0 < 2 ^ i * 41 ^ j)).trans_lt
      htSmall'
  obtain ⟨b, hb⟩ := cofactor_complete D (Finset.mem_powerset.mpr hD) hDlt
  have hbare : 2 ^ i * 41 ^ j < 16777216 :=
    (hform.symm ▸ Nat.le_mul_of_pos_right (2 ^ i * 41 ^ j) hDpos).trans_lt htSmall'
  have hpEq : p = 2 * q * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 24) (l := 5) hbare (by decide) (by decide)
  exact no_prime_in_table a ⟨i, hi⟩ ⟨j, hj⟩ b (by rw [hb, ← hform]) htSmall htq hBlock hlo hpEq (hP p hp).1

end OMA.Erdos1052Z41With26407
