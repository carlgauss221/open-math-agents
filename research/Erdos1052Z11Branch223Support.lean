import Erdos1052Z11Branch223Sieve

namespace OMA.Erdos1052Z11Branch223Sieve
set_option maxRecDepth 8192

private theorem factorization_le_of_lt_power {x q a : ℕ}
    (hx : 0 < x) (hq : q.Prime) (hlt : x < q ^ (a + 1)) :
    x.factorization q ≤ a := by
  by_contra! h
  have hd := (hq.pow_dvd_iff_le_factorization hx.ne').mpr (show a + 1 ≤ x.factorization q by omega)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hx hd)

private theorem small_supported_dvd {x D : ℕ}
    (hx : 0 < x) (hsmall : x < 1784) (hD : D ≠ 0)
    (h2 : 2 ^ 10 ∣ D) (h11 : 11 ^ 3 ∣ D)
    (h : ∀ q : ℕ, q.Prime → q ∣ x → q = 2 ∨ q = 11 ∨ 43 ≤ q ∧ q ∣ D) :
    x ∣ D := by
  apply (Nat.factorization_le_iff_dvd hx.ne' hD).mp
  intro q
  by_cases hz : x.factorization q = 0
  · simp [hz]
  have hq : q.Prime := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_prime x hn)
  have hd : q ∣ x := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_dvd hn)
  rcases h q hq hd with rfl | rfl | ⟨h43, hDq⟩
  · exact (factorization_le_of_lt_power hx Nat.prime_two (by omega)).trans
      ((Nat.prime_two.pow_dvd_iff_le_factorization hD).mp h2)
  · exact (factorization_le_of_lt_power hx (by norm_num : Nat.Prime 11) (by omega)).trans
      (((show Nat.Prime 11 by norm_num).pow_dvd_iff_le_factorization hD).mp h11)
  · have hq2 : x < q ^ (1 + 1) := by
      have := Nat.mul_le_mul h43 h43
      rw [show q ^ (1 + 1) = q * q by ring]
      omega
    exact (factorization_le_of_lt_power hx hq hq2).trans ((hq.dvd_iff_one_le_factorization hD).mp hDq)

theorem successor_dvd_envelope_of_supported {x : ℕ}
    (hx : 0 < x) (hsmall : x < 1784)
    (h : ∀ q : ℕ, q.Prime → q ∣ x →
      q = 2 ∨ q = 11 ∨ q = 43 ∨ q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967) :
    x ∣ successorEnvelope := by
  refine small_supported_dvd hx hsmall (by decide) (by decide) (by decide) ?_
  intro q hq hd
  rcases h q hq hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem cofactor_dvd_envelope_of_supported {x : ℕ}
    (hx : 0 < x) (hsmall : x < 1784)
    (h : ∀ q : ℕ, q.Prime → q ∣ x →
      q = 2 ∨ q = 11 ∨ q = 43 ∨ q = 223 ∨ q = 241 ∨ q = 967) :
    x ∣ supplierEnvelope := by
  refine small_supported_dvd hx hsmall (by decide) (by decide) (by decide) ?_
  intro q hq hd
  rcases h q hq hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

def branchCore : Finset ℕ := {3, 5, 7, 31, 43, 61, 127, 223, 241, 967}

private theorem smaller_support_dvd {P : Finset ℕ} {p q : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hpP : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p + 1) : q < p := by
  have h := two_mul_le hq hq2 (hP p hpP).1 (hP p hpP).2 hd
  have := hq.two_le
  omega

theorem extra_ge_1783_of_core_structure {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ P)
    (consumed : ∀ p ∈ P, p ∉ branchCore → ∀ q ∈ ({3, 5, 7, 31, 61} : Finset ℕ), ¬ q ∣ p + 1)
    {p : ℕ} (hp : p ∈ P) (hn : p ∉ branchCore) : 1783 ≤ p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_contra! hlt
    have hs : p + 1 ∣ successorEnvelope := by
      refine successor_dvd_envelope_of_supported (by omega) (by omega) ?_
      intro q hq hqd
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      by_cases hq11 : q = 11
      · exact Or.inr (Or.inl hq11)
      have hqP := closed p hp q hq hq2 hq11 hqd
      have hqp := smaller_support_dvd hP hp hq hq2 hqd
      have hqC : q ∈ branchCore := by
        by_contra hne
        have := ih q hqp hqP hne
        omega
      have hC : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
          q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 := by simpa [branchCore] using hqC
      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (exfalso; exact consumed p hp hn _ (by decide) hqd) | decide
    apply hn
    simpa [branchCore] using prime_below_1783_of_supported_successor (hP p hp).1 hlt hs

theorem supplier_127_of_core_structure {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ P)
    (consumed : ∀ p ∈ P, p ∉ branchCore → ∀ q ∈ ({3, 5, 7, 31, 61} : Finset ℕ), ¬ q ∣ p + 1)
    (squarefree127 : ∀ p ∈ P, ¬ 127 * 127 ∣ p + 1)
    {p : ℕ} (hp : p ∈ P) (h127 : 127 ∣ p + 1) : p = 240283 ∨ 452881 ≤ p := by
  by_cases hlt : p < 452881
  · left
    have hn : p ∉ branchCore := by
      intro h
      simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at h127
    have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hd254 : 254 ∣ p + 1 :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 127) hd2 h127
    obtain ⟨k, hk⟩ := hd254
    refine supplier_127_below_452881_of_supported_cofactor (hP p hp).1 hlt hk ?_
    refine cofactor_dvd_envelope_of_supported (by omega) (by omega) ?_
    intro q hq hqd
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    by_cases hq11 : q = 11
    · exact Or.inr (Or.inl hq11)
    have hqd' : q ∣ p + 1 := hqd.trans ⟨254, by omega⟩
    have hqP := closed p hp q hq hq2 hq11 hqd'
    have hqC : q ∈ branchCore := by
      by_contra hne
      have hlo := extra_ge_1783_of_core_structure hP closed consumed hqP hne
      have := Nat.le_of_dvd (show 0 < k by omega) hqd
      omega
    have hC : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
        q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 := by simpa [branchCore] using hqC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (exfalso; exact consumed p hp hn _ (by decide) hqd') | decide | skip
    obtain ⟨a, ha⟩ := hqd
    exfalso
    apply squarefree127 p hp
    exact ⟨2 * a, by omega⟩
  · exact Or.inr (by omega)

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem sixty_one_dvd_eleven_pow_add_one {e : ℕ} (he : e % 4 = 2) :
    61 ∣ 1 + 11 ^ e := by
  obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 2 := ⟨e / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem branch223_cutoffs_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (h223P : 223 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    (∀ p ∈ P, p ∉ branchCore → 1783 ≤ p) ∧
    (∀ p ∈ P, 127 ∣ p + 1 → p = 240283 ∨ 452881 ≤ p) := by
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, F3, -, -, F6, F7, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP hz (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have h61P := F7 61 (by decide) (by decide) (by decide) h61d
  have closed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ P := by
    intro p hp q hq hq2 hq11 hqd
    exact F1 q hq hq2 (by simpa using hq11) p hp hqd
  have consumed : ∀ p ∈ P, p ∉ branchCore → ∀ q ∈ ({3, 5, 7, 31, 61} : Finset ℕ),
      ¬ q ∣ p + 1 := by
    intro p hp hn q hq hd
    have hC : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 61 := by simpa using hq
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · have hp5 := h3 p hp hd
      exact hn (hp5 ▸ (by decide : 5 ∈ branchCore))
    · exact h5 p hp hd
    · have hp223 := F3 7 (by decide) (by decide) (by decide) p hp 223 h223P hd (by decide)
      exact hn (hp223 ▸ (by decide : 223 ∈ branchCore))
    · have hp61 := F3 31 (by decide) (by decide) (by decide) p hp 61 h61P hd (by decide)
      exact hn (hp61 ▸ (by decide : 61 ∈ branchCore))
    · exact F8 61 (by decide) (by decide) (by decide) h61d p hp hd
  exact ⟨fun _ hp hn => extra_ge_1783_of_core_structure hP closed consumed hp hn,
    fun _ hp hd => supplier_127_of_core_structure hP closed consumed
      (F6 127 (by decide) (by decide) (by decide)) hp hd⟩

/-- The sieve and the supplier cutoff on unitary perfect numbers with 223 present. -/
theorem branch223_cutoffs {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2) (h223 : 223 ∣ n) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ branchCore → 1783 ≤ p) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → 127 ∣ p + 1 →
      p = 240283 ∨ 452881 ≤ p) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hz := branch223_cutoffs_of_balance hP hm he (hmem (by decide) (by decide) (by decide) h223) E
  exact ⟨fun p hp hp2 hp11 hd hc => hz.1 p (hmem hp hp2 hp11 hd) hc,
    fun p hp hp2 hp11 hd h127 => hz.2 p (hmem hp hp2 hp11 hd) h127⟩

end OMA.Erdos1052Z11Branch223Sieve
