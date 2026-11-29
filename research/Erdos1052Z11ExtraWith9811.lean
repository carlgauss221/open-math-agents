import Erdos1052Z11Require8191Without1783
import Erdos1052Z11Require5323Without1783
import Erdos1052Z11CutoffWith9811
import Erdos1052Z11SourcesWith9811
import Erdos1052Z11Required5503Without1783
import Erdos1052Z11Sources5503After223
import Erdos1052Z11Source127Without1783
import Erdos1052Z11Close166237
import Erdos1052Z11Exclude862117
import Erdos1052Z11ExcludeOnly524287
import Erdos1052Z11FineLeavesFirstLayer
import Batteries.Tactic.OpenPrivate
import Erdos1052Z11At166237Bounds
import Erdos1052Z11Without1783Suppliers
import Erdos1052Z11SourcesAfterSeven

namespace OMA.Erdos1052Z11ExtraWith9811

open scoped BigOperators
open OMA.Erdos1052Z11CutoffWith9811 (core)
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen kernel_balance_one one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11At166237Bounds
open OMA.Erdos1052Z11FineLeavesFirstLayer (fineRemainder)
open OMA.Erdos1052Z11Branch223Sieve (branch223_cutoffs_of_balance)
open OMA.Erdos1052Z11SourcesAfterSeven (lower_bound_for_sources_of_43_and_241)

open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287
open private two_dvd_succ from Erdos1052Z11UniqueSource862117
open private assigned131071_ge from Erdos1052Z11Force58321With862117

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def W (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * (W 9811 * B 2374261))
  else if p = 223 then W 223 * (W 9811 * B 2374261)
  else if p = 9811 then W p * B 2374261
  else if p = 43 then W 43 * (W 5503 * B 3874111)
  else if p = 127 then W 127 * B 1000000
  else if p = 241 then W 241 * B 1000000
  else if p = 967 then W 967 * (W 1933 * B 3726823)
  else if p = 1933 then W 1933 * B 3726823
  else if p = 8191 then W 8191 * B 1000000
  else if p = 5323 then W 5323 * B 1000000
  else if p = 117127 then W 117127 * B 5153587
  else if p = 131071 then W p * B 4194271
  else if p = 5503 then W p * B 3874111
  else B p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) : W p ≤ weight p ∧ weight p ≤ B p := by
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
    norm_num [weight, W, B]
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
    norm_num [weight, W, B]
  by_cases h5323 : p = 5323
  · subst p
    norm_num [weight, W, B]
  by_cases h117127 : p = 117127
  · subst p
    norm_num [weight, W, B]
  by_cases h131071 : p = 131071
  · subst p
    norm_num [weight, W, B]
  by_cases h5503 : p = 5503
  · subst p
    norm_num [weight, W, B]
  by_cases h9811 : p = 9811
  · subst p
    norm_num [weight, W, B]
  have hw : weight p = B p := by
    simp only [weight, h3, h5, h31, h61, h7, h223, h43, h127, h241, h967, h1933, h8191, h5323, h117127, h131071, h5503, h9811, if_false]
  rw [hw]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hw : (1 : ℚ) ≤ W p := by
    unfold W
    exact le_add_of_nonneg_right (by positivity)
  exact hw.trans (weight_bounds hp).1

private theorem far {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight c) :
    W c * weight p ≤ weight c := by
  have hbp : weight p ≤ B N := (weight_bounds (hN.trans hp)).2.trans (B_anti hN hp)
  exact (mul_le_mul_of_nonneg_left hbp (by unfold W; positivity)).trans hcap

theorem exclude_with_cutoff {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14)
    (he4 : e % 4 = 2) (h13 : 13 ∉ P) (h1783 : 1783 ∉ P)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (hno166237 : 166237 ∉ P) (hno862117 : 862117 ∉ P)
    (h5503 : 5503 ∈ P) (hC : core ⊆ P)
    (hcut : ∀ p ∈ P, p ∉ core → 1000000 ≤ p)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    False := by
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
  have he10 : 10 ≤ e := by
    by_contra! hsmall
    have eq : e = 6 := by omega
    exact h13 (F7 13 (by decide) (by decide) (by decide)
      (eq.symm ▸ (by decide +kernel : 13 ∣ 1 + 11 ^ 6)))
  have cutoff_sources {p c : ℕ} (hp : p ∈ P)
      (hc : c = 127 ∨ c = 241 ∨ c = 5323 ∨ c = 8191) (hd : c ∣ p + 1) :
      1000000 ≤ p := by
    apply hcut p hp
    intro hpc
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hpc
    rcases hc with rfl | rfl | rfl | rfl <;>
      rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
  have step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ B c → W c * weight p ≤ weight c := by
    intro p hp c _ hd hmin hne
    have hm' (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) : c ≤ q :=
      hmin q hq hq2 (by simpa using hq11) hqd
    by_cases hc3 : c = 3
    · subst c
      have heq := F3 3 (by decide) (by decide) (by decide) p hp 5 h5P hd (by decide)
      subst p
      norm_num [W, B, weight]
    by_cases hc5 : c = 5
    · subst c
      exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    by_cases hc31 : c = 31
    · subst c
      have heq := F3 31 (by decide) (by decide) (by decide) p hp 61 h61P hd (by decide)
      subst p
      norm_num [W, B, weight]
    by_cases hc61 : c = 61
    · subst c
      exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p
      norm_num [W, B, weight]
    by_cases hc223 : c = 223
    · subst c
      have eq := F3 223 (by decide) (by decide) (by decide) p hp 9811
        (hC (by decide)) hd (by decide)
      subst p
      norm_num [W, B, weight]
    by_cases hc9811 : c = 9811
    · subst c
      exact far (N := 2374261) (by decide)
        (OMA.Erdos1052Z11SourcesWith9811.assigned_source9811_ge hP E hC hp hd hm')
        (by norm_num [W, B, weight])
    by_cases hc43 : c = 43
    · subst c
      have eq := F3 43 (by decide) (by decide) (by decide) p hp 5503 h5503 hd (by decide)
      subst p
      norm_num [W, B, weight]
    by_cases hc5503 : c = 5503
    · subst c
      rcases OMA.Erdos1052Z11Sources5503After223.source5503_cases_of_balance
        hP hm4 he4 h223 h5503 E hp hd with rfl | rfl | hlo
      · exact ((by decide : ¬ 5503 ≤ 127) (hm' 127 (by decide) (by decide) (by decide) (by decide))).elim
      · exact ((by decide : ¬ 5503 ≤ 223) (hm' 223 (by decide) (by decide) (by decide) (by decide))).elim
      · exact far (N := 3874111) (by decide) hlo (by norm_num [W, B, weight])
    by_cases hc127 : c = 127
    · subst c
      exact far (N := 1000000) (by decide) (cutoff_sources hp (Or.inl rfl) hd)
        (by norm_num [W, B, weight])
    by_cases hc241 : c = 241
    · subst c
      exact far (N := 1000000) (by decide) (cutoff_sources hp (Or.inr (Or.inl rfl)) hd)
        (by norm_num [W, B, weight])
    by_cases hc967 : c = 967
    · subst c
      have heq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      subst p
      norm_num [weight]
    by_cases hc1933 : c = 1933
    · subst c
      obtain ⟨r, hr, _⟩ := (OMA.Erdos1052Z11Without1783.suppliers_of_balance hP hm4 hm28 he4
        h223 h1933 h1783 E).2
      have heq := F3 1933 (by decide) (by decide) (by decide) p hp r hr.1 hd hr.2.1
      subst p
      have hlo : 3726823 ≤ r := by
        rcases hr.2.2 with rfl | rfl | hlo
        · exact (hno166237 hr.1).elim
        · exact (hno862117 hr.1).elim
        · exact hlo
      exact far (N := 3726823) (by decide) hlo (by norm_num [W, B, weight])
    by_cases hc8191 : c = 8191
    · subst c
      exact far (N := 1000000) (by decide) (cutoff_sources hp (Or.inr (Or.inr (Or.inr rfl))) hd)
        (by norm_num [W, B, weight])
    by_cases hc5323 : c = 5323
    · subst c
      exact far (N := 1000000) (by decide) (cutoff_sources hp (Or.inr (Or.inr (Or.inl rfl))) hd)
        (by norm_num [W, B, weight])
    by_cases hc117127 : c = 117127
    · subst c
      exact far (N := 5153587) (by decide)
        (three_assigned_source_bounds (hP p hp).1 (hP p hp).2 (Or.inr (Or.inr rfl)) hd hm')
        (by norm_num [W, B, weight])
    by_cases hc131071 : c = 131071
    · subst c
      exact far (N := 4194271) (by decide)
        (assigned131071_ge (hP p hp).1 (hP p hp).2 hd hm')
        (by norm_num [W, B, weight])
    exact (hne (by simp [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc5503, hc43, hc127, hc241,
      hc967, hc1933, hc8191, hc5323, hc117127, hc131071, hc9811])).elim
  have hB : ∀ q ∈ P, W q ≤ weight q ∧ weight q ≤ B q := fun q hq => weight_bounds (hP q hq).1.two_le
  obtain ⟨L, hLP, hLeaf, hmain⟩ := master_gen hP hK (by positivity : 0 < 11 ^ e) E weight hB step
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hD (p : ℕ) (hp : p ∈ L) : 1 ≤ weight p ∧ weight p ≤ B p :=
    ⟨weight_one (hLp p hp).1.two_le, (hB p (hLP hp)).2⟩
  let omitted : Finset ℕ := {117127, 131071, 524287}
  let leafWeight := fun p : ℕ => if p ∈ omitted then (1 : ℚ) else weight p
  have noOmitted (p : ℕ) (hp : p ∈ L) : p ∉ omitted := by
    intro h
    simp only [omitted, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;>
      exact (by decide : ¬ 1000000 ≤ _) (hcut _ (hLP hp) (by decide))
  have heqLeaf (p : ℕ) (hp : p ∈ L) : leafWeight p = weight p := if_neg (noOmitted p hp)
  have hLeafOne (p : ℕ) (hp : 2 ≤ p) : 1 ≤ leafWeight p := by
    by_cases h : p ∈ omitted
    · simp [leafWeight, h]
    · simpa [leafWeight, h] using (weight_one (p := p) hp)
  have hMf := mersenne_product_with524287 leafWeight (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have heq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (heq ▸ hqd)))
    (fun p hp => by rw [heqLeaf p (Finset.mem_filter.mp hp).1]; exact hD p (Finset.mem_filter.mp hp).1)
    hLeafOne
  have hZf := OMA.Erdos1052Z11FineLeavesFirstLayer.leaf_product leafWeight (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => by rw [heqLeaf p (Finset.mem_filter.mp hp).1]; exact hD p (Finset.mem_filter.mp hp).1)
    (hLeafOne _ (by decide)) (hLeafOne _ (by decide)) (hLeafOne _ (by decide))
    (hLeafOne _ (by decide)) (hLeafOne _ (by decide)) (hLeafOne _ (by decide))
  have heqM : ∏ p ∈ M, leafWeight p = ∏ p ∈ M, weight p :=
    Finset.prod_congr rfl (fun p hp => heqLeaf p (Finset.mem_filter.mp hp).1)
  have heqZ : ∏ p ∈ Z, leafWeight p = ∏ p ∈ Z, weight p :=
    Finset.prod_congr rfl (fun p hp => heqLeaf p (Finset.mem_filter.mp hp).1)
  rw [heqM] at hMf
  rw [heqZ] at hZf
  have hM : (∏ p ∈ M, weight p) ≤
      (weight 3 * weight 7 * weight 31 * weight 127 * weight 8191) * (1073741824 / 1073741822) := by
    simpa [leafWeight, omitted] using hMf
  have hZ : (∏ p ∈ Z, weight p) ≤
      (weight 43 * weight 241 * weight 967 * weight 5323 * weight 10307263) * fineRemainder := by
    simpa [leafWeight, omitted] using hZf
  have hsplit : ∏ p ∈ L, weight p = (∏ p ∈ M, weight p) * ∏ p ∈ Z, weight p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) weight
  let C : ℚ := ((weight 3 * weight 7 * weight 31 * weight 127 * weight 8191) * (1073741824 / 1073741822)) *
      ((weight 43 * weight 241 * weight 967 * weight 5323 * weight 10307263) * fineRemainder)
  have htot : ∏ p ∈ L, weight p ≤ C := by
    rw [hsplit]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p (Finset.mem_filter.mp hp).1).1)
      (by decide +kernel)
  have hratio : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    rw [add_div, div_self (by positivity : (11 : ℚ) ^ e ≠ 0)]
    exact add_comm _ _
  rw [hratio] at hmain
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 22 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm22)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he10)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 10) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp).1) (by positivity)
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 10) * C < 2 := by decide +kernel
  exact (not_lt_of_ge (hmain.trans hcap)) hnum

/-- With 1783 absent and 9811 present, there is an additional
simple odd prime below 1000000. -/
theorem extra_below_million {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n) (h1933 : 1933 ∣ n)
    (h1783 : ¬ 1783 ∣ n) (h9811 : 9811 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ∉ core ∧ p < 1000000 := by
  by_contra hn
  have h8191 := OMA.Erdos1052Z11Require8191Without1783.required_8191
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933 h1783
  have h5323 := OMA.Erdos1052Z11Require5323Without1783.required_5323
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933 h1783
  have h5503 := OMA.Erdos1052Z11Required5503Without1783.required_5503
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933 h1783
  obtain ⟨hz, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hz, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ n.factorization 11 → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp
      (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, F7, _⟩ := facts hP hK E
  obtain ⟨h3, h5, _, _⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  have h61 : 61 ∈ P := F7 61 (by decide) (by decide) (by decide)
    (sixty_one_dvd_eleven_pow_add_one he4)
  have h223P : 223 ∈ P := memP (by norm_num) (by decide) (by decide) h223
  have h1933P : 1933 ∈ P := memP (by norm_num) (by decide) (by decide) h1933
  have h5503P : 5503 ∈ P := memP (by norm_num) (by decide) (by decide) h5503
  have hC : core ⊆ P := by
    intro p hp
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact F1 7 (by decide) (by decide) (by decide) 223 h223P (by decide)
    · exact F1 31 (by decide) (by decide) (by decide) 61 h61 (by decide)
    · exact F1 43 (by decide) (by decide) (by decide) 5503 h5503P (by decide)
    · exact h61
    · exact memP (by norm_num) (by decide) (by decide) h127
    · exact h223P
    · exact memP (by norm_num) (by decide) (by decide) h241
    · exact F1 967 (by decide) (by decide) (by decide) 1933 h1933P (by decide)
    · exact h1933P
    · exact memP (by norm_num) (by decide) (by decide) h5323
    · exact h5503P
    · exact memP (by norm_num) (by decide) (by decide) h9811
    · exact memP (by norm_num) (by decide) (by decide) h8191
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have no166 := OMA.Erdos1052Z11Close166237.no166237_without1783
    h hS he he4 hm hm4 hm28 h13 h223 h1933 h1783
  have no862 := OMA.Erdos1052Z11Exclude862117.excludes_862117
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933
  exact exclude_with_cutoff hP hm he hm4 hm28 he4
    (fun hp => h13 (hpd hp)) (fun hp => h1783 (hpd hp)) h223P h1933P
    (fun hp => no166 (hpd hp)) (fun hp => no862 (hpd hp)) h5503P hC
    (fun p hp hout => by
      by_contra! hlo
      exact hn ⟨p, (hP p hp).1, hpd hp, (hP p hp).2,
        by simpa using (Finset.mem_filter.mp hp).2, hout, hlo⟩) E

end OMA.Erdos1052Z11ExtraWith9811
