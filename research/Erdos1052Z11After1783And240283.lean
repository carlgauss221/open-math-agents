import Erdos1052Z11Source117127At240283
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11After1783And240283

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5)

open OMA.Erdos1052Z11ValuationWith240283 (core)
open private cofactors cutoff_of_balance shape_of_supported_successor sixty_one_dvd_seed
  from Erdos1052Z11Source117127At240283

set_option maxRecDepth 32768
set_option maxHeartbeats 700000

private def compositeCases : List (ℕ × ℕ) := [
  (28527, 3),
  (29160, 2),
  (29281, 7),
  (30847, 109),
  (30927, 3),
  (30975, 3),
  (32767, 7),
  (39225, 3),
  (42415, 5),
  (42525, 3),
  (42591, 3),
  (45055, 5),
  (57055, 5),
  (58320, 2),
  (58563, 3),
  (61695, 3),
  (61855, 5),
  (61951, 41),
  (65535, 3),
  (78451, 19),
  (84831, 3),
  (85051, 17),
  (85183, 7),
  (90111, 3),
  (114111, 3),
  (116641, 7),
  (116643, 3),
  (123391, 163),
  (123711, 3),
  (123903, 3),
  (156903, 3),
  (161050, 2),
  (169663, 13),
  (170103, 3),
  (170367, 3),
  (180223, 229),
  (215742, 2)]

private def compositeWitness (p : ℕ) : ℕ :=
  (((compositeCases.find? (fun row => row.1 == p)).map Prod.snd).getD 0)

private def verifiedRow (p : ℕ) : Bool :=
  if 25300 ≤ p ∧ p < 228223 ∧ p ≠ 58321 ∧ p ≠ 117127 ∧ p ≠ 131071 then
    let d := compositeWitness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedA (a : ℕ) : Bool :=
  (List.range 6).all (fun b =>
    cofactors.all (fun c => verifiedRow (2 ^ a * 11 ^ b * c - 1)))

private theorem checked_a_0 : checkedA 0 = true := by decide
private theorem checked_a_1 : checkedA 1 = true := by decide
private theorem checked_a_2 : checkedA 2 = true := by decide
private theorem checked_a_3 : checkedA 3 = true := by decide
private theorem checked_a_4 : checkedA 4 = true := by decide
private theorem checked_a_5 : checkedA 5 = true := by decide
private theorem checked_a_6 : checkedA 6 = true := by decide
private theorem checked_a_7 : checkedA 7 = true := by decide
private theorem checked_a_8 : checkedA 8 = true := by decide
private theorem checked_a_9 : checkedA 9 = true := by decide
private theorem checked_a_10 : checkedA 10 = true := by decide
private theorem checked_a_11 : checkedA 11 = true := by decide
private theorem checked_a_12 : checkedA 12 = true := by decide
private theorem checked_a_13 : checkedA 13 = true := by decide
private theorem checked_a_14 : checkedA 14 = true := by decide
private theorem checked_a_15 : checkedA 15 = true := by decide
private theorem checked_a_16 : checkedA 16 = true := by decide
private theorem checked_a_17 : checkedA 17 = true := by decide

private theorem checked_rows (a : ℕ) (ha : a ≤ 17) : checkedA a = true := by
  interval_cases a
  · exact checked_a_0
  · exact checked_a_1
  · exact checked_a_2
  · exact checked_a_3
  · exact checked_a_4
  · exact checked_a_5
  · exact checked_a_6
  · exact checked_a_7
  · exact checked_a_8
  · exact checked_a_9
  · exact checked_a_10
  · exact checked_a_11
  · exact checked_a_12
  · exact checked_a_13
  · exact checked_a_14
  · exact checked_a_15
  · exact checked_a_16
  · exact checked_a_17

private theorem candidate_of_shape {p a b c : ℕ}
    (hp : p.Prime) (hlo : 25300 ≤ p) (hhi : p < 228223)
    (ha : a ≤ 17) (hb : b ≤ 5) (hc : c ∈ cofactors)
    (h : 2 ^ a * 11 ^ b * c = p + 1) :
    p = 58321 ∨ p = 117127 ∨ p = 131071 := by
  by_contra! hne
  have h_a := checked_rows a ha
  unfold checkedA at h_a
  have h_b := List.all_eq_true.mp h_a b (List.mem_range.mpr (Nat.lt_succ_of_le hb))
  have row := List.all_eq_true.mp h_b c hc
  have hsub : 2 ^ a * 11 ^ b * c - 1 = p := by rw [h, Nat.add_sub_cancel]
  rw [hsub] at row
  have positive : 25300 ≤ p ∧ p < 228223 ∧ p ≠ 58321 ∧ p ≠ 117127 ∧ p ≠ 131071 :=
    ⟨hlo, hhi, hne.1, hne.2.1, hne.2.2⟩
  have witness : 1 < compositeWitness p ∧ compositeWitness p < p ∧ compositeWitness p ∣ p :=
    of_decide_eq_true (by
      simpa only [verifiedRow, if_pos positive] using row)
  exact Nat.not_prime_of_dvd_of_lt witness.2.2 witness.1 witness.2.1 hp

private theorem child_lt_of_two_mul_le {q p : ℕ} (hq : 2 ≤ q)
    (h : 2 * q ≤ p + 1) : q < p := by
  omega

/-- With 1783, 1933 and the shared source 240283, only three additional simple
primes can lie below 228223. -/
theorem additional_prime_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) :
    ∀ p ∈ P, p ∉ core → p < 228223 → p = 58321 ∨ p = 117127 ∨ p = 131071 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hout hhi
    have upper : p + 1 ≤ 228223 := Nat.succ_le_of_lt hhi
    have hlo := cutoff_of_balance hP E hC hp hout
    have hs : (p + 1).primeFactors ⊆ ({2, 11, 241, 1783, 1933, 58321} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      by_cases hq2 : q = 2
      · subst q; decide
      by_cases hq11 : q = 11
      · subst q; decide
      have hqIn := F1 q hqP hq2 (Finset.notMem_singleton.mpr hq11) p hp hqd
      have sm := two_mul_le hqP hq2 (hP p hp).1 (hP p hp).2 hqd
      have hqLt : q < p := child_lt_of_two_mul_le hqP.two_le sm
      by_cases hqC : q ∈ core
      · have hd : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
          q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 ∨ q = 1783 ∨ q = 1933 ∨
          q = 240283 := by
          simpa only [core, Finset.mem_insert, Finset.mem_singleton] using hqC
        have uniq (c r : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
            (hr : r ∈ core) (hdp : c ∣ p + 1) (hdr : c ∣ r + 1) : False :=
          hout ((F3 c hc hc2 (Finset.notMem_singleton.mpr hc11) p hp r (hC hr) hdp hdr) ▸ hr)
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl
        · exact (hout ((h3 p hp hqd) ▸ (by decide : 5 ∈ core))).elim
        · exact (h5 p hp hqd).elim
        · exact (uniq 7 223 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 31 61 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 43 240283 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (F8 61 hqP (by decide) (by decide) (sixty_one_dvd_seed he) p hp hqd).elim
        · exact (uniq 127 240283 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 223 1783 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · decide
        · exact (uniq 967 1933 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · decide
        · decide
        · exact ((by decide : ¬ (480566 : ℕ) ≤ 228223) (sm.trans upper)).elim
      · rcases ih q hqLt hqIn hqC (hqLt.trans hhi) with rfl | rfl | rfl
        · decide
        · exact ((by decide : ¬ (234254 : ℕ) ≤ 228223) (sm.trans upper)).elim
        · exact ((by decide : ¬ (262142 : ℕ) ≤ 228223) (sm.trans upper)).elim
    obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor hhi hs (by
      intro q hq
      have hc : q = 241 ∨ q = 1783 ∨ q = 1933 ∨ q = 58321 := by simpa using hq
      rcases hc with rfl | rfl | rfl | rfl <;> exact F6 _ (by norm_num) (by decide) (by decide) p hp)
    exact candidate_of_shape (hP p hp).1 hlo hhi ha hb hc hshape

/-- In the branch with 1783 and 240283, only 58321, 117127, and 131071
can be additional simple prime divisors below 228223. -/
theorem additional_prime_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (h223 : 223 ∣ n) (h241 : 241 ∣ n) (h967 : 967 ∣ n) (h1783 : 1783 ∣ n)
    (h1933 : 1933 ∣ n) (h240283 : 240283 ∣ n) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ core → p < 228223 →
      p = 58321 ∨ p = 117127 ∨ p = 131071) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ n.factorization 11 → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, F7, _⟩ := facts hP hK E
  obtain ⟨h3P, h5P, _, _⟩ := setup5 hP (by decide) (by decide) E hm
  have h223P := hmem (by decide : Nat.Prime 223) (by decide) (by decide) h223
  have h240283P := hmem (by norm_num : Nat.Prime 240283) (by decide) (by decide) h240283
  have h61P := F7 61 (by decide) (by decide) (by decide) (sixty_one_dvd_seed he)
  have hC : core ⊆ P := by
    intro q hq
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact h3P
    · exact h5P
    · exact F1 7 (by decide) (by decide) (by decide) 223 h223P (by decide)
    · exact F1 31 (by decide) (by decide) (by decide) 61 h61P (by decide)
    · exact F1 43 (by decide) (by decide) (by decide) 240283 h240283P (by decide)
    · exact h61P
    · exact F1 127 (by decide) (by decide) (by decide) 240283 h240283P (by decide)
    · exact h223P
    · exact hmem (by decide) (by decide) (by decide) h241
    · exact hmem (by decide) (by decide) (by decide) h967
    · exact hmem (by decide) (by decide) (by decide) h1783
    · exact hmem (by decide) (by decide) (by decide) h1933
    · exact h240283P
  intro p hp hp2 hp11 hd hout hhi
  exact additional_prime_of_balance hP E hm he hC p (hmem hp hp2 hp11 hd) hout hhi

end OMA.Erdos1052Z11After1783And240283
