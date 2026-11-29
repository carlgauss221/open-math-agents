import Erdos1052Z11At166237Bounds
import Erdos1052Z11FineLeaves
import Erdos1052Z11At862117Bounds
import Erdos1052Z11Source43After223
import Erdos1052Z11SourcesAfterSeven

namespace OMA.Erdos1052Z11ForceAt862117

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen kernel_balance_one one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11At166237Bounds (three_assigned_source_bounds mersenne_product)
open OMA.Erdos1052Z11At862117Bounds
open OMA.Erdos1052Z11Source43After223 (source43_cases)
open OMA.Erdos1052Z11FineLeaves (fineRemainder)
open OMA.Erdos1052Z11Branch223Sieve (branch223_cutoffs_of_balance)
open OMA.Erdos1052Z11SourcesAfterSeven (lower_bound_for_sources_of_43_and_241)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def W (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def weight (P : Finset ℕ) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * B 862117)
  else if p = 223 then W 223 * B 862117
  else if p = 43 then W 43 * (if 5503 ∈ P then W 5503 * B 242131 else B 30271)
  else if p = 127 then W 127 * B 452881
  else if p = 241 then W 241 * B 58321
  else if p = 967 then W 967 * W 1933
  else if p = 1933 then W 1933
  else if p = 8191 then W 8191 * (if 16381 ∈ P then W 16381 * B 720763 else B 262111)
  else if p = 16381 then W 16381 * B 720763
  else if p = 5323 then (if 5323 ∈ P then W 5323 * B 234211 else 1)
  else if p = 117127 then W 117127 * B 5153587
  else if p = 5503 then W 5503 * B 242131
  else B p

private theorem weight_bounds {P : Finset ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hmem : p = 5323 → 5323 ∈ P) : W p ≤ weight P p ∧ weight P p ≤ B p := by
  by_cases h3 : p = 3
  · subst p
    norm_num [weight, W, B]
  by_cases h5 : p = 5
  · subst p
    norm_num [weight, W, B]
  by_cases h31 : p = 31
  · subst p
    norm_num [weight, W, B]
  by_cases h61 : p = 61
  · subst p
    norm_num [weight, W, B]
  by_cases h7 : p = 7
  · subst p
    norm_num [weight, W, B]
  by_cases h223 : p = 223
  · subst p
    norm_num [weight, W, B]
  by_cases h43 : p = 43
  · subst p
    by_cases hx : 5503 ∈ P <;> norm_num [weight, W, B, hx]
  by_cases h127 : p = 127
  · subst p
    norm_num [weight, W, B]
  by_cases h241 : p = 241
  · subst p
    norm_num [weight, W, B]
  by_cases h967 : p = 967
  · subst p
    norm_num [weight, W, B]
  by_cases h1933 : p = 1933
  · subst p
    norm_num [weight, W, B]
  by_cases h8191 : p = 8191
  · subst p
    by_cases hx : 16381 ∈ P <;> norm_num [weight, W, B, hx]
  by_cases h16381 : p = 16381
  · subst p
    norm_num [weight, W, B]
  by_cases h5323 : p = 5323
  · subst p
    norm_num [weight, W, B, hmem rfl]
  by_cases h117127 : p = 117127
  · subst p
    norm_num [weight, W, B]
  by_cases h5503 : p = 5503
  · subst p
    norm_num [weight, W, B]
  have hw : weight P p = B p := by
    simp only [weight, h3, h5, h31, h61, h7, h223, h43, h127, h241, h967, h1933, h8191, h16381, h5323, h117127, h5503, if_false]
  rw [hw]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem weight_one {P : Finset ℕ} {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight P p := by
  by_cases h : p = 5323 ∧ 5323 ∉ P
  · obtain ⟨rfl, hno⟩ := h
    norm_num [weight, hno]
  have hw : (1 : ℚ) ≤ W p := by
    unfold W
    exact le_add_of_nonneg_right (by positivity)
  exact hw.trans (weight_bounds hp (fun he => by
    by_contra hn
    exact h ⟨he, hn⟩)).1

private theorem far {P : Finset ℕ} {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p) (hpP : p ∈ P)
    (hcap : W c * B N ≤ weight P c) :
    W c * weight P p ≤ weight P c := by
  have hbp : weight P p ≤ B N :=
    (weight_bounds (hN.trans hp) (fun he => he ▸ hpP)).2.trans (B_anti hN hp)
  exact (mul_le_mul_of_nonneg_left hbp (by unfold W; positivity)).trans hcap

private theorem force_of_balance {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14)
    (he4 : e % 4 = 2) (h13 : 13 ∉ P)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h862117 : 862117 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    5503 ∈ P ∧ 16381 ∈ P ∧ 5323 ∈ P := by
  by_contra hfail
  let β := weight P
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, F2, F3, F4, _, _, F7, F8⟩ := facts hP hK E
  obtain ⟨_, h5P, _, _⟩ := setup5 hP hz (by decide) E hm4
  have h61d : 61 ∣ 1 + 11 ^ e := by
    obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 2 := ⟨e / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h61P := F7 61 (by decide) (by decide) (by decide) h61d
  have h5d : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hm22 : 22 ≤ m := by
    by_contra! hsmall
    have hm18 : m = 18 := by omega
    exact h13 (F2 13 (by decide) (by decide) (by decide) (hm18.symm ▸ (by decide +kernel : 13 ∣ 2 ^ 18 + 1)))
  have step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ B c → W c * β p ≤ β c := by
    intro p hp c hcP hd hmin hne
    have hm' (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) : c ≤ q :=
      hmin q hq hq2 (by simpa using hq11) hqd
    by_cases hc3 : c = 3
    · subst c
      have heq := F3 3 (by decide) (by decide) (by decide) p hp 5 h5P hd (by decide)
      subst p
      norm_num [β, W, B, weight]
    by_cases hc5 : c = 5
    · subst c
      exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    by_cases hc31 : c = 31
    · subst c
      have heq := F3 31 (by decide) (by decide) (by decide) p hp 61 h61P hd (by decide)
      subst p
      norm_num [β, W, B, weight]
    by_cases hc61 : c = 61
    · subst c
      exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p
      norm_num [β, W, B, weight]
    by_cases hc223 : c = 223
    · subst c
      have heq := F3 223 (by decide) (by decide) (by decide) p hp 862117 h862117 hd (by decide)
      subst p
      norm_num [β, weight]
    by_cases hc43 : c = 43
    · subst c
      rcases source43_cases hP hm4 he4 h223 E hp hd with rfl | hlo
      · norm_num [β, weight, hp]
      · apply far (N := 30271) (by decide) hlo hp
        by_cases h5503 : 5503 ∈ P <;> norm_num [W, B, weight, h5503]
    by_cases hc127 : c = 127
    · subst c
      rcases (branch223_cutoffs_of_balance hP hm4 he4 h223 E).2 p hp hd with rfl | hlo
      · have hbad := hm' 43 (by decide) (by decide) (by decide) (by decide)
        omega
      · exact far (N := 452881) (by decide) hlo hp (by norm_num [W, B, weight])
    by_cases hc241 : c = 241
    · subst c
      have hlo := lower_bound_for_sources_of_43_and_241 hP E hm4 he4 h13 (Or.inl h223) hp (Or.inr rfl) hd
      exact far (N := 58321) (by decide) (by simpa using hlo) hp (by norm_num [W, B, weight])
    by_cases hc967 : c = 967
    · subst c
      have heq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      subst p
      norm_num [β, weight]
    by_cases hc1933 : c = 1933
    · subst c
      have heq := F3 1933 (by decide) (by decide) (by decide) p hp 862117 h862117 hd (by decide)
      subst p
      have hbad := hm' 223 (by decide) (by decide) (by decide) (by decide)
      omega
    by_cases hc8191 : c = 8191
    · subst c
      rcases source8191_assigned_cases (hP p hp).1 (hP p hp).2 hd hm' with rfl | hlo
      · norm_num [β, weight, hp]
      · apply far (N := 262111) (by decide) hlo hp
        by_cases h16381 : 16381 ∈ P <;> norm_num [W, B, weight, h16381]
    by_cases hc16381 : c = 16381
    · subst c
      exact far (N := 720763) (by decide)
        (three_assigned_source_bounds (hP p hp).1 (hP p hp).2 (Or.inr (Or.inl rfl)) hd hm') hp
        (by norm_num [W, B, weight])
    by_cases hc5323 : c = 5323
    · subst c
      exact far (N := 234211) (by decide)
        (three_assigned_source_bounds (hP p hp).1 (hP p hp).2 (Or.inl rfl) hd hm') hp
        (by norm_num [W, B, weight, hcP])
    by_cases hc117127 : c = 117127
    · subst c
      exact far (N := 5153587) (by decide)
        (three_assigned_source_bounds (hP p hp).1 (hP p hp).2 (Or.inr (Or.inr rfl)) hd hm') hp
        (by norm_num [W, B, weight])
    by_cases hc5503 : c = 5503
    · subst c
      exact far (N := 242131) (by decide)
        (source5503_assigned_lower (hP p hp).1 (hP p hp).2 hd hm') hp
        (by norm_num [W, B, weight])
    exact (hne (by simp [β, weight, hc3, hc5, hc31, hc61, hc7, hc223, hc43, hc127, hc241,
      hc967, hc1933, hc8191, hc16381, hc5323, hc117127, hc5503])).elim
  have hB : ∀ q ∈ P, W q ≤ β q ∧ β q ≤ B q :=
    fun q hq => weight_bounds (hP q hq).1.two_le (fun he => he ▸ hq)
  obtain ⟨L, hLP, hLeaf, hmain⟩ := master_gen hP hK (by positivity : 0 < 11 ^ e) E β hB step
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hD (p : ℕ) (hp : p ∈ L) : 1 ≤ β p ∧ β p ≤ B p :=
    ⟨weight_one (P := P) (hLp p hp).1.two_le, (hB p (hLP hp)).2⟩
  have hM := mersenne_product β (L := M) (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have heq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (heq ▸ hqd))) (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    (weight_one (P := P) (by decide)) (weight_one (P := P) (by decide)) (weight_one (P := P) (by decide))
    (weight_one (P := P) (by decide)) (weight_one (P := P) (by decide))
  have hZ := OMA.Erdos1052Z11FineLeaves.leaf_product β (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    (weight_one (P := P) (by decide)) (weight_one (P := P) (by decide)) (weight_one (P := P) (by decide))
    (weight_one (P := P) (by decide)) (weight_one (P := P) (by decide)) (weight_one (P := P) (by decide))
  have hsplit : ∏ p ∈ L, β p = (∏ p ∈ M, β p) * ∏ p ∈ Z, β p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) β
  let C : ℚ := ((β 3 * β 7 * β 31 * β 127 * β 8191) * (65536 / 65534)) *
      ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * fineRemainder)
  have hMpos : 0 ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (65536 / 65534) := by
    have h3 : 0 ≤ β 3 := zero_le_one.trans (weight_one (P := P) (by decide))
    have h7 : 0 ≤ β 7 := zero_le_one.trans (weight_one (P := P) (by decide))
    have h31 : 0 ≤ β 31 := zero_le_one.trans (weight_one (P := P) (by decide))
    have h127 : 0 ≤ β 127 := zero_le_one.trans (weight_one (P := P) (by decide))
    have h8191 : 0 ≤ β 8191 := zero_le_one.trans (weight_one (P := P) (by decide))
    positivity
  have htot : ∏ p ∈ L, β p ≤ C := by
    rw [hsplit]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p (Finset.mem_filter.mp hp).1).1) hMpos
  have hratio : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    rw [add_div, div_self (by positivity : (11 : ℚ) ^ e ≠ 0)]
    exact add_comm _ _
  rw [hratio] at hmain
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 22 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm22)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 6) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp).1) (by positivity)
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 6) * C < 2 := by
    by_cases h5503 : 5503 ∈ P <;> by_cases h16381 : 16381 ∈ P <;> by_cases h5323 : 5323 ∈ P
    · exact (hfail ⟨h5503, h16381, h5323⟩).elim
    all_goals
      simp [C, β, weight, h5503, h16381, h5323]
      decide +kernel
  exact (not_lt_of_ge (hmain.trans hcap)) hnum

/-- The 862117 configuration forces the three small primes together. -/
theorem forced_862117 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h223 : 223 ∣ n) (h1933 : 1933 ∣ n) (h862117 : 862117 ∣ n) :
    5503 ∣ n ∧ 16381 ∣ n ∧ 5323 ∣ n ∧ 8191 ∣ n := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  obtain ⟨h5503, h16381, h5323⟩ := force_of_balance hP hm he hm4 hm28 he4 (fun hp => h13 (hpd hp))
    (hmem (by norm_num) (by decide) (by decide) h223)
    (hmem (by norm_num) (by decide) (by decide) h1933)
    (hmem (by norm_num) (by decide) (by decide) h862117) E
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ n.factorization 11 → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h8191 := F1 8191 (by norm_num) (by decide) (by decide) 16381 h16381 (by decide)
  exact ⟨hpd h5503, hpd h16381, hpd h5323, hpd h8191⟩

end OMA.Erdos1052Z11ForceAt862117
