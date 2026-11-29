import Erdos1052Z11Source5503Existence
import Batteries.Tactic.OpenPrivate
import Erdos1052Z11Branch223Support

namespace OMA.Erdos1052Z11Sources5503After223

open scoped BigOperators
open private no_seed5503 from Erdos1052Z11Source5503Existence
open OMA.Erdos1052Z11Branch223Sieve
  (branchCore branch223_cutoffs_of_balance successorEnvelope successor_dvd_envelope_of_supported)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def witness : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 17
  | 32 => 3
  | 44 => 3
  | 64 => 43
  | 88 => 7
  | 121 => 5
  | 128 => 3
  | 176 => 3
  | 241 => 5
  | 242 => 3
  | 254 => 3
  | 256 => 5
  | _ => 0

private def validCell (k : ℕ) : Bool :=
  let p := 11006 * k - 1
  let d := witness k
  if k ∣ successorEnvelope ∧ ¬ 43 ∣ k ∧ 2 ≤ p ∧ p ≠ 1397761 ∧ p ≠ 2454337 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified_cells : (List.range 352).all validCell = true := by decide +kernel

private theorem sieve {p k : ℕ} (hp : p.Prime) (h : p + 1 = 11006 * k) (hk : k < 352)
    (hd : k ∣ successorEnvelope) (hn : ¬ 43 ∣ k) : p = 1397761 ∨ p = 2454337 := by
  by_contra! hne
  have he : 11006 * k - 1 = p := by omega
  have hc := List.all_eq_true.mp verified_cells k (List.mem_range.mpr hk)
  have hcond : k ∣ successorEnvelope ∧ ¬ 43 ∣ k ∧
      2 ≤ 11006 * k - 1 ∧ 11006 * k - 1 ≠ 1397761 ∧ 11006 * k - 1 ≠ 2454337 :=
    ⟨hd, hn, he.symm ▸ hp.two_le, he.symm ▸ hne.1, he.symm ▸ hne.2⟩
  have hw := of_decide_eq_true (by simpa only [validCell, if_pos hcond] using hc)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 (he.symm ▸ hp)

private theorem sixty_one_dvd_eleven_pow_add_one {e : ℕ} (he : e % 4 = 2) :
    61 ∣ 1 + 11 ^ e := by
  obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 2 := ⟨e / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- With 223 and 5503 present, a small source of 5503 also supplies 127 or 223. -/
theorem source5503_cases_of_balance {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (h223 : 223 ∈ P) (h5503 : 5503 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hp : p ∈ P) (hd : 5503 ∣ p + 1) : p = 1397761 ∨ p = 2454337 ∨ 3874111 ≤ p := by
  by_cases hlarge : 3874111 ≤ p
  · exact Or.inr (Or.inr hlarge)
  have hpc : p ∉ branchCore := by
    intro h
    simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, _, F7, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have h61P := F7 61 (by decide) (by decide) (by decide) h61d
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hd11006 : 11006 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5503) hd2 hd
  obtain ⟨k, hk⟩ := hd11006
  have hkpos : 0 < k := by omega
  have hsmall : k < 352 := by omega
  have hkd : k ∣ p + 1 := ⟨11006, by omega⟩
  have h43k : ¬ 43 ∣ k := by
    intro h43
    have hpeq := F3 43 (by decide) (by decide) (by decide) p hp 5503 h5503 (h43.trans hkd) (by decide)
    exact (by decide : ¬ 5503 ∣ (5503 + 1 : ℕ)) (hpeq ▸ hd)
  suffices hs : k ∣ successorEnvelope by
    rcases sieve (hP p hp).1 hk hsmall hs h43k with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  refine successor_dvd_envelope_of_supported hkpos (by omega) ?_
  intro q hq hqk
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  by_cases hq11 : q = 11
  · exact Or.inr (Or.inl hq11)
  have hqd := hqk.trans hkd
  have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
  have hqC : q ∈ branchCore := by
    by_contra hne
    have hlo := (branch223_cutoffs_of_balance hP hm he h223 E).1 q hqP hne
    have := Nat.le_of_dvd hkpos hqk
    omega
  have hs : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
      q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 := by simpa [branchCore] using hqC
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hpc (h3src p hp hqd ▸ (by decide : 5 ∈ branchCore))).elim
  · exact (h5no p hp hqd).elim
  · exact (hpc (F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hqd
      (by decide) ▸ (by decide : 223 ∈ branchCore))).elim
  · exact (hpc (F3 31 (by decide) (by decide) (by decide) p hp 61 h61P hqd
      (by decide) ▸ (by decide : 61 ∈ branchCore))).elim
  · decide
  · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hqd).elim
  · decide
  · decide
  · decide
  · decide

/-- The unique simple source of 5503 has two possibilities below 3874111.
The second also supplies 223, which excludes 9811. -/
theorem unique_source5503 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (h223 : 223 ∣ n) (h5503 : 5503 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 5503 ∣ p + 1 ∧
      ((p = 1397761 ∧ 127 ∣ p + 1) ∨
        (p = 2454337 ∧ 223 ∣ p + 1 ∧ ¬ 9811 ∣ n) ∨ 3874111 ≤ p) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz : Nat.Prime 11 := by decide
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hppf {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ n.factorization 11 → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hpr : Nat.Prime 5503 := by norm_num
  have h5503P := hmem hpr (by decide) (by decide) h5503
  have hd : 5503 ∣ ∏ p ∈ P, (p + 1) := by
    have hd' : 5503 ∣ (2 ^ padicValNat 2 n + 1) * (1 + 11 ^ n.factorization 11) *
        ∏ p ∈ P, (p + 1) := by
      rw [E]
      exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) h5503P).mul_left _
    rcases hpr.dvd_mul.mp hd' with hseed | ht
    · rcases hpr.dvd_mul.mp hseed with hseed2 | hseed11
      · exact (no_seed5503 2 hm hseed2).elim
      · exact (no_seed5503 11 he (by simpa [Nat.add_comm] using hseed11)).elim
    · exact ht
  obtain ⟨p, hp, hsupply⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hd
  have hp11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hp).2
  have ha := source5503_cases_of_balance hP hm he
    (hmem (by norm_num) (by decide) (by decide) h223) h5503P E hp hsupply
  have alternatives :
      (p = 1397761 ∧ 127 ∣ p + 1) ∨
        (p = 2454337 ∧ 223 ∣ p + 1 ∧ ¬ 9811 ∣ n) ∨ 3874111 ≤ p := by
    rcases ha with rfl | rfl | hlo
    · exact Or.inl ⟨rfl, by norm_num⟩
    · refine Or.inr (Or.inl ⟨rfl, by decide, ?_⟩)
      intro h
      have eq := F3 223 (by decide) (by decide) (by decide) 9811
        (hmem (by norm_num) (by decide) (by decide) h) 2454337 hp (by decide) (by decide)
      norm_num at eq
    · exact Or.inr (Or.inr hlo)
  refine ⟨p, ⟨(hP p hp).1, Nat.dvd_of_mem_primeFactors (hppf hp),
    hs p (hppf hp) (hP p hp).2 hp11, hsupply, alternatives⟩, ?_⟩
  intro q hq
  have hq2 : q ≠ 2 := fun hq2 => (by decide : ¬ 5503 ∣ (2 + 1 : ℕ))
    (hq2 ▸ hq.2.2.2.1)
  have hq11 : q ≠ 11 := fun hq11 => (by decide : ¬ 5503 ∣ (11 + 1 : ℕ))
    (hq11 ▸ hq.2.2.2.1)
  exact F3 5503 hpr (by decide) (by decide) q (hmem hq.1 hq2 hq11 hq.2.1) p hp hq.2.2.2.1 hsupply

end OMA.Erdos1052Z11Sources5503After223
