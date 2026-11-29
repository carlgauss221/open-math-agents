import Erdos1052Z11Without1783Sieve

namespace OMA.Erdos1052Z11Without1783

open scoped BigOperators
open OMA.Erdos1052Z11Branch223Sieve
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem seed_avoidance {b q t L d r : ℕ}
    (hL : 0 < L) (hdL : d ∣ L) (hq : 1 < q) (ht : t % d ≠ r)
    (period : b ^ L % q = 1)
    (test : (List.range L).all (fun i => decide (i % d = r ∨ (b ^ i + 1) % q ≠ 0)) = true) :
    ¬ q ∣ b ^ t + 1 := by
  have hperiod : b ^ (L * (t / L)) % q = 1 := by
    rw [pow_mul, Nat.pow_mod, period, one_pow, Nat.mod_eq_of_lt hq]
  have hpow : b ^ t % q = b ^ (t % L) % q := by
    calc
      _ = b ^ (t % L + L * (t / L)) % q := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, Nat.mul_mod, hperiod, mul_one, Nat.mod_mod]
  have hmod : (b ^ t + 1) % q = (b ^ (t % L) + 1) % q := by
    calc
      _ = (b ^ t % q + 1 % q) % q := Nat.add_mod _ _ _
      _ = (b ^ (t % L) % q + 1 % q) % q := by rw [hpow]
      _ = _ := (Nat.add_mod _ _ _).symm
  intro h
  have hw := List.all_eq_true.mp test (t % L) (List.mem_range.mpr (Nat.mod_lt _ hL))
  rw [decide_eq_true_eq, Nat.mod_mod_of_dvd _ hdL] at hw
  exact (hw.resolve_left ht) (hmod ▸ Nat.mod_eq_zero_of_dvd h)

private theorem binary_does_not_supply_1933 {m : ℕ} (hm : m % 28 ≠ 14) :
    ¬ 1933 ∣ 2 ^ m + 1 :=
  seed_avoidance (b := 2) (L := 644) (by decide) (by decide) (by decide) hm
    (by decide +kernel) (by decide +kernel)

private theorem repeated_does_not_supply_1933 {e : ℕ} (he : ¬ 7 ∣ e / 2) :
    ¬ 1933 ∣ 11 ^ e + 1 := by
  have ht : e % 28 ≠ 14 := by
    intro h
    apply he
    exact ⟨2 * (e / 28) + 1, by omega⟩
  exact seed_avoidance (b := 11) (L := 28) (by decide) (by decide) (by decide) ht
    (by decide +kernel) (by decide +kernel)

private theorem binary_does_not_supply_223 (m : ℕ) : ¬ 223 ∣ 2 ^ m + 1 :=
  seed_avoidance (b := 2) (L := 37) (d := 1) (r := 1)
    (by decide) (by decide) (by decide) (by omega) (by decide +kernel) (by decide +kernel)

private theorem repeated_does_not_supply_223 {e : ℕ} (he : e % 4 = 2) :
    ¬ 223 ∣ 11 ^ e + 1 :=
  seed_avoidance (b := 11) (L := 222) (d := 2) (r := 1)
    (by decide) (by decide) (by decide) (by omega) (by decide +kernel) (by decide +kernel)

private theorem simple_supplier_exists {P : Finset ℕ} {m e q : ℕ}
    (hq : q.Prime) (hqP : q ∈ P) (hm : ¬ q ∣ 2 ^ m + 1) (he : ¬ q ∣ 11 ^ e + 1)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    ∃ p ∈ P, q ∣ p + 1 := by
  have hd : q ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hqP).mul_left _
  rcases hq.dvd_mul.mp hd with h | h
  · exact ((hq.dvd_mul.mp h).elim hm (by simpa [Nat.add_comm] using he)).elim
  · exact (Prime.dvd_finsetProd_iff hq.prime _).mp h

private theorem pow11_supported {e : ℕ} (c : ℕ) (hc : c.Prime) (hd : c ∣ 11 ^ e) :
    c ∈ ({11} : Finset ℕ) := by
  exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hd))

private theorem source_factor_dvd {d e : ℕ} (he : e % 4 = 2) (hd : d ∣ e / 2) :
    11 ^ (2 * d) + 1 ∣ 1 + 11 ^ e := by
  obtain ⟨k, hk⟩ := hd
  have hkOdd : Odd k := by
    rw [Nat.odd_iff]
    have hhalf : (e / 2) % 2 = 1 := by omega
    rw [hk, Nat.mul_mod] at hhalf
    by_contra! h
    have hkEven : k % 2 = 0 := by omega
    rw [hkEven, mul_zero, Nat.zero_mod] at hhalf
    contradiction
  have heq : e = (2 * d) * k := calc
    e = 2 * (e / 2) := by omega
    _ = 2 * (d * k) := congrArg (fun j => 2 * j) hk
    _ = (2 * d) * k := (Nat.mul_assoc 2 d k).symm
  have h := hkOdd.nat_add_dvd_pow_add_pow (11 ^ (2 * d) : ℕ) 1
  rw [one_pow, ← pow_mul, ← heq] at h
  simpa only [add_comm] using h

private theorem sixty_one_dvd_eleven_pow_add_one {e : ℕ} (he : e % 4 = 2) :
    61 ∣ 1 + 11 ^ e :=
  (by decide : 61 ∣ 11 ^ (2 * 1) + 1).trans (source_factor_dvd he (one_dvd _))

theorem seven_not_dvd_half_exponent_of_balance {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    ¬ 7 ∣ e / 2 := by
  intro hd
  obtain ⟨_, _, _, _, _, _, F7, _⟩ := facts hP (pow11_supported (e := e)) E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have h29d := (by decide +kernel : 29 ∣ 11 ^ (2 * 7) + 1).trans (source_factor_dvd he hd)
  have h29P := F7 29 (by decide) (by decide) (by decide) h29d
  exact h5no 29 h29P (by decide)

private theorem source_cofactor_dvd_envelope {P : Finset ℕ} {m e p c k : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2) (h223 : 223 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hp : p ∈ P) (hc : c = 223 ∨ c = 1933) (hd : c ∣ p + 1)
    (hpos : 0 < k) (hk : k < 1783) (hdk : k ∣ p + 1) :
    k ∣ successorEnvelope := by
  obtain ⟨F1, _, F3, _, _, _, F7, F8⟩ := facts hP (pow11_supported (e := e)) E
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have h61P := F7 61 (by decide) (by decide) (by decide) h61d
  have hpCore : p ∉ branchCore := by
    intro h
    simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at h
    rcases hc with rfl | rfl <;>
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
  refine successor_dvd_envelope_of_supported hpos (by omega) ?_
  intro q hq hqk
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  by_cases hq11 : q = 11
  · exact Or.inr (Or.inl hq11)
  have hqd := hqk.trans hdk
  have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
  have hqC : q ∈ branchCore := by
    by_contra hne
    have hlo := (branch223_cutoffs_of_balance hP hm he h223 E).1 q hqP hne
    have := Nat.le_of_dvd hpos hqk
    omega
  have hs : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
      q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 := by simpa [branchCore] using hqC
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hpCore (h3src p hp hqd ▸ (by decide : 5 ∈ branchCore))).elim
  · exact (h5no p hp hqd).elim
  · exact (hpCore (F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hqd
      (by decide) ▸ (by decide : 223 ∈ branchCore))).elim
  · exact (hpCore (F3 31 (by decide) (by decide) (by decide) p hp 61 h61P hqd
      (by decide) ▸ (by decide : 61 ∈ branchCore))).elim
  · decide
  · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hqd).elim
  · decide
  · decide
  · decide
  · decide

private theorem twice_dvd_of_dvd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) : 2 * c ∣ p + 1 := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  exact hc.mul_dvd_of_dvd_of_dvd hd2 hd

theorem suppliers_of_balance {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he : e % 4 = 2)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h1783 : 1783 ∉ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    (∃! p, p ∈ P ∧ 223 ∣ p + 1 ∧ (p = 9811 ∨ 215863 ≤ p)) ∧
    (∃! p, p ∈ P ∧ 1933 ∣ p + 1 ∧ (p = 166237 ∨ p = 862117 ∨ 3726823 ≤ p)) := by
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP (pow11_supported (e := e)) E
  have h7e := seven_not_dvd_half_exponent_of_balance hP hm he E
  constructor
  · obtain ⟨p, hp, hd⟩ := simple_supplier_exists (by decide) h223
      (binary_does_not_supply_223 m) (repeated_does_not_supply_223 he) E
    refine ⟨p, ⟨hp, hd, ?_⟩, fun q hq => F3 223 (by decide) (by decide) (by decide) q hq.1 p hp hq.2.1 hd⟩
    by_cases hlo : 215863 ≤ p
    · exact Or.inr hlo
    obtain ⟨k, hk⟩ := twice_dvd_of_dvd (hP p hp).1 (hP p hp).2 (by decide) hd
    have heq : p + 1 = 446 * k := hk
    have hdiv := source_cofactor_dvd_envelope (k := k) hP hm he h223 E hp (Or.inl rfl) hd
      (by omega) (by omega) ⟨446, by omega⟩
    exact (sieve223 (hP p hp).1 heq hdiv).resolve_left (fun hp1783 => h1783 (hp1783 ▸ hp))
  · obtain ⟨p, hp, hd⟩ := simple_supplier_exists (by decide) h1933
      (binary_does_not_supply_1933 hm28) (repeated_does_not_supply_1933 h7e) E
    refine ⟨p, ⟨hp, hd, ?_⟩, fun q hq => F3 1933 (by decide) (by decide) (by decide) q hq.1 p hp hq.2.1 hd⟩
    by_cases hlo : 3726823 ≤ p
    · exact Or.inr (Or.inr hlo)
    obtain ⟨k, hk⟩ := twice_dvd_of_dvd (hP p hp).1 (hP p hp).2 (by decide) hd
    have heq : p + 1 = 3866 * k := hk
    have hdiv := source_cofactor_dvd_envelope (k := k) hP hm he h223 E hp (Or.inr rfl) hd
      (by omega) (by omega) ⟨3866, by omega⟩
    exact sieve1933 (hP p hp).1 heq hdiv

/-- Both simple suppliers and their finite alternatives in the 1933 branch without 1783. -/
theorem suppliers {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14)
    (h223 : 223 ∣ n) (h1933 : 1933 ∣ n) (h1783 : ¬ 1783 ∣ n) :
    (∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 223 ∣ p + 1 ∧
      (p = 9811 ∨ 215863 ≤ p)) ∧
    (∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 1933 ∣ p + 1 ∧
      (p = 166237 ∨ p = 862117 ∨ 3726823 ≤ p)) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hppf {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n := Nat.dvd_of_mem_primeFactors (hppf hp)
  have hval {p : ℕ} (hp : p ∈ P) : n.factorization p = 1 :=
    hs p (hppf hp) (hP p hp).2 (by simpa using (Finset.mem_filter.mp hp).2)
  have ht := suppliers_of_balance hP hm hm28 he
    (hmem (by decide) (by decide) (by decide) h223)
    (hmem (by decide) (by decide) (by decide) h1933)
    (fun hp => h1783 (hpd hp)) E
  have bridge {c : ℕ} {S : ℕ → Prop} (hc2 : ¬ c ∣ 2 + 1) (hc11 : ¬ c ∣ 11 + 1)
      (h0 : ∃! p : ℕ, p ∈ P ∧ c ∣ p + 1 ∧ S p) :
      ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ c ∣ p + 1 ∧ S p := by
    obtain ⟨p, hp, hu⟩ := h0
    refine ⟨p, ⟨(hP p hp.1).1, hpd hp.1, hval hp.1, hp.2⟩, ?_⟩
    intro q hq
    have hq2 : q ≠ 2 := fun he => hc2 (he ▸ hq.2.2.2.1)
    have hq11 : q ≠ 11 := fun he => hc11 (he ▸ hq.2.2.2.1)
    exact hu q ⟨hmem hq.1 hq2 hq11 hq.2.1, hq.2.2.2⟩
  exact ⟨bridge (by decide) (by decide) ht.1, bridge (by decide) (by decide) ht.2⟩

end OMA.Erdos1052Z11Without1783
