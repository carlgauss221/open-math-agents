import Erdos1052H2Z41Required11005766773After7414796863

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources

/-- The core containing the smaller supplier of 5502883387. -/
def coreWith11005766773After741 : Finset ℕ := insert 11005766773 coreWith7414796863After275

def sourceTargetAfter110And741 : Fin 3 → ℕ := ![2096893, 11005766773, 14825182783]
def sourceMultiplierCutoffAfter110And741 : Fin 3 → ℕ := ![131072, 32, 16]

private def oddFactors : Finset ℕ := {3361, 26407}
private def cofactor : Fin 3 → ℕ := ![1, 3361, 26407]

private theorem cofactor_complete : ∀ D ∈ oddFactors.powerset, ∏ r ∈ D, r < 131072 →
    ∃ a : Fin 3, cofactor a = ∏ r ∈ D, r := by decide

private def rowDivisors (a i : ℕ) : Array ℕ :=
  match a, i with
  | 0, 0 => #[0, 0, 397, 0, 0, 0, 0, 0, 0, 3]
  | 0, 1 => #[0, 0, 3]
  | 0, 2 => #[0, 0, 17]
  | 0, 3 => #[0, 3]
  | 0, 4 => #[0, 5, 0, 0, 0, 0, 5]
  | 0, 5 => #[0, 3, 0, 0, 0, 0, 3]
  | 0, 6 => #[0, 0, 0, 0, 0, 0, 11]
  | 0, 9 => #[0, 0, 0, 11]
  | 0, 10 => #[0, 0, 0, 3]
  | 0, 11 => #[0, 0, 0, 19]
  | 0, 14 => #[7]
  | 0, 15 => #[3]
  | 0, 16 => #[5]
  | 1, 2 => #[7]
  | 1, 3 => #[3]
  | 1, 4 => #[5]
  | 2, 2 => #[43]
  | 2, 3 => #[3]
  | _, _ => #[]

private def checkedCell (a : Fin 3) (i : Fin 17) (j : Fin 4) (b : Fin 3) : Bool :=
  let q := sourceTargetAfter110And741 a
  let t := 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactor b
  let p := 2 * q * t - 1
  let d := (rowDivisors a i).getD ((j : ℕ) * 3 + (b : ℕ)) 0
  if t < sourceMultiplierCutoffAfter110And741 a ∧ ¬ q ∣ t ∧ 60000000000 ≤ p then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (a : Fin 3) (i : Fin 17) : Bool :=
  (List.finRange 4).all (fun j => (List.finRange 3).all (checkedCell a i j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem checked_rows (a : Fin 3) : (List.finRange 17).all (checkedRow a) = true := by
  fin_cases a <;> decide

private theorem no_prime_in_table (a : Fin 3) (i : Fin 17) (j : Fin 4) (b : Fin 3) {p t : ℕ}
    (hform : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactor b = t)
    (ht : t < sourceMultiplierCutoffAfter110And741 a) (htq : ¬ sourceTargetAfter110And741 a ∣ t)
    (hlo : 60000000000 ≤ p) (hpEq : p = 2 * sourceTargetAfter110And741 a * t - 1)
    (hp : p.Prime) : False := by
  have hRow := (List.all_eq_true.mp (checked_rows a)) i (by simp)
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp hRow) j (by simp))) b (by simp)
  have hband := And.intro ht (And.intro htq hlo)
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors a i).getD ((j : ℕ) * 3 + (b : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, hform, ← hpEq, if_pos hband] using h
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp

private theorem target_odd (a : Fin 3) : ¬ 2 ∣ sourceTargetAfter110And741 a := by
  fin_cases a <;> decide

private theorem target_ne_41 (a : Fin 3) : sourceTargetAfter110And741 a ∉ ({41} : Finset ℕ) := by
  fin_cases a <;> decide

private theorem multiplier_le (a : Fin 3) : sourceMultiplierCutoffAfter110And741 a ≤ 131072 := by
  fin_cases a <;> decide

set_option maxHeartbeats 2000000 in
/-- Any source above the small-prime cutoff of the three listed targets
satisfies the corresponding strengthened lower bound. -/
theorem supplier_lower_bound_after_11005766773_and_7414796863 {m e p : ℕ} {P : Finset ℕ}
    (a : Fin 3) (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : coreWith11005766773After741 ⊆ P)
    (hq : sourceTargetAfter110And741 a ∈ P) (hp : p ∈ P) (hlo : 60000000000 ≤ p)
    (hd : sourceTargetAfter110And741 a ∣ p + 1) :
    2 * sourceTargetAfter110And741 a * sourceMultiplierCutoffAfter110And741 a - 1 ≤ p := by
  by_contra! hlarge
  let q := sourceTargetAfter110And741 a
  have hBaseSub : coreWith5502883387 ⊆ coreWith11005766773After741 := by decide
  have hBase : coreWith5502883387 ⊆ P := hBaseSub.trans hCore
  have hout : p ∉ coreWith11005766773After741 := by
    have hsmall : ∀ r ∈ coreWith11005766773After741, r < 60000000000 := by decide
    exact fun h => (not_lt_of_ge hlo) (hsmall p h)
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (target_odd a) hd
  have htSmall : t < sourceMultiplierCutoffAfter110And741 a := by
    fin_cases a <;> dsimp [sourceTargetAfter110And741, sourceMultiplierCutoffAfter110And741] at ht hlarge ⊢ <;>
      clear * - ht hlarge <;> omega
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨_, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have htq : ¬ q ∣ t := by
    intro hD
    apply F6 q (hP q hq).1 (hP q hq).2 (target_ne_41 a) p hp
    rw [ht, show 2 * q * t = 2 * (q * t) by ring]
    exact (mul_dvd_mul (dvd_refl q) hD).mul_left 2
  have hCut (r : ℕ) (hr : r ∈ P) (hOut : r ∉ coreWith11005766773After741) : 131072 ≤ r :=
    (by decide : 131072 ≤ 1308618604).trans
      (simple_prime_cutoff_with_5502883387 hP E hBase hr (fun h => hOut (hBaseSub h)))
  have hClass : ∀ r ∈ coreWith11005766773After741, r < 131072 →
      r ∈ oddFactors ∨ r = 5 ∨ ∃ u ∈ coreWith11005766773After741, r ∣ u + 1 := by decide
  have htSmall' : t < 131072 := htSmall.trans_le (multiplier_le a)
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hout ht htpos htSmall'
  have hDpos : 0 < ∏ r ∈ D, r := by
    apply Finset.prod_pos
    intro r hr
    have h := hD hr
    simp only [oddFactors, Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hDlt : ∏ r ∈ D, r < 131072 :=
    (hform.symm ▸ Nat.le_mul_of_pos_left (∏ r ∈ D, r) (by positivity : 0 < 2 ^ i * 41 ^ j)).trans_lt
      htSmall'
  obtain ⟨b, hb⟩ := cofactor_complete D (Finset.mem_powerset.mpr hD) hDlt
  have hbare : 2 ^ i * 41 ^ j < 131072 :=
    (hform.symm ▸ Nat.le_mul_of_pos_right (2 ^ i * 41 ^ j) hDpos).trans_lt htSmall'
  have hpEq : p = 2 * q * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 17) (l := 4) hbare (by decide) (by decide)
  exact no_prime_in_table a ⟨i, hi⟩ ⟨j, hj⟩ b (by rw [hb, ← hform]) htSmall htq hlo hpEq (hP p hp).1

end OMA.Erdos1052Z41With26407
