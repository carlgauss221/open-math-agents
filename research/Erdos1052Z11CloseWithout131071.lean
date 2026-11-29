import Erdos1052Z11ExtraBelow676147
import Erdos1052Z11AllSmallAfter234211
import Erdos1052Z11ExcludeOnly524287
import Erdos1052Z11After234211Cases
import Erdos1052Z11Source466567
import Erdos1052Z11Source468421
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CloseWithout131071

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11At166237Bounds (three_assigned_source_bounds)
open OMA.Erdos1052Z11FineLeaves (fineRemainder)
open OMA.Erdos1052Z11Shared5503Source (assigned_source5503_ge)
open OMA.Erdos1052Z11UniqueSource862117 (lower_bound)
open OMA.Erdos1052Z11ExtraBelow676147 (core)
open private W B from Erdos1052Z11Force58321With862117
open private weight weight_bounds weight_one weight_le_B outside_core from Erdos1052Z11ExtraBelow676147
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z11ForceAt862117 (forced_862117)
open OMA.Erdos1052Z11Force58321With862117 (forced_58321)
open OMA.Erdos1052Z11NextAfter58321 (forced_117127_or_131071)
open OMA.Erdos1052Z11Force234211Without131071 (forced_234211)
open private coreList from Erdos1052Z11ExtraBelow676147
open private prime862117 from Erdos1052Z11UniqueSource862117
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private def refinedWeight (p : ℕ) : ℚ :=
  if p = 466567 then W p * B 20528947
  else if p = 468421 then W p * B 20610523
  else weight p

private theorem refinedBounds {p : ℕ} (hp : 2 ≤ p) (hno131 : p ≠ 131071) :
    W p ≤ refinedWeight p ∧ refinedWeight p ≤ B p := by
  by_cases h466 : p = 466567
  · subst p
    decide +kernel
  by_cases h468 : p = 468421
  · subst p
    decide +kernel
  simpa only [refinedWeight, h466, h468, if_false] using weight_bounds hp hno131

private theorem refinedOne (p : ℕ) (hp : 2 ≤ p) : 1 ≤ refinedWeight p := by
  by_cases h466 : p = 466567
  · subst p
    decide +kernel
  by_cases h468 : p = 468421
  · subst p
    decide +kernel
  simpa only [refinedWeight, h466, h468, if_false] using weight_one p hp

private theorem refinedLeB {p : ℕ} (hp : 2 ≤ p) : refinedWeight p ≤ B p := by
  by_cases h466 : p = 466567
  · subst p
    decide +kernel
  by_cases h468 : p = 468421
  · subst p
    decide +kernel
  simpa only [refinedWeight, h466, h468, if_false] using weight_le_B hp

private theorem far {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ refinedWeight c) : W c * refinedWeight p ≤ refinedWeight c :=
  (mul_le_mul_of_nonneg_left ((refinedLeB (hN.trans hp)).trans (B_anti hN hp))
    (by unfold W; positivity)).trans hcap

private theorem exclude_of_cutoff {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he4 : e % 4 = 2) (h13 : 13 ∉ P)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h862117 : 862117 ∈ P)
    (h5503 : 5503 ∈ P) (h16381 : 16381 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h58321 : 58321 ∈ P) (hno131 : 131071 ∉ P) (h234 : 234211 ∈ P)
    (hcut : ∀ p ∈ P, p ∉ core → p ≠ 466567 → p ≠ 468421 → p ≠ 524287 → 676147 ≤ p) : False := by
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
      refinedWeight c ≠ B c → W c * refinedWeight p ≤ refinedWeight c := by
    intro p hp c hcP hd hmin hne
    have mins (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
        c ≤ q := hmin q hq hq2 (by simpa using hq11) hqd
    by_cases heq3 : c = 3
    · subst c
      have eq := F3 3 (by decide) (by decide) (by decide) p hp 5 h5P hd (by decide)
      subst p
      decide +kernel
    by_cases heq5 : c = 5
    · subst c
      exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    by_cases heq31 : c = 31
    · subst c
      have eq := F3 31 (by decide) (by decide) (by decide) p hp 61 h61P hd (by decide)
      subst p
      decide +kernel
    by_cases heq61 : c = 61
    · subst c
      exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    by_cases heq7 : c = 7
    · subst c
      have eq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p
      decide +kernel
    by_cases heq223 : c = 223
    · subst c
      have eq := F3 223 (by decide) (by decide) (by decide) p hp 862117 h862117 hd (by decide)
      subst p
      decide +kernel
    by_cases heq862117 : c = 862117
    · subst c
      exact far (N := 27587743) (by decide) (lower_bound (hP p hp).1 (hP p hp).2 hd) (by decide +kernel)
    by_cases heq43 : c = 43
    · subst c
      have eq := F3 43 (by decide) (by decide) (by decide) p hp 5503 h5503 hd (by decide)
      subst p
      decide +kernel
    by_cases heq5503 : c = 5503
    · subst c
      exact far (N := 3874111) (by decide)
        (assigned_source5503_ge hP hm4 he4 h223 h5503 h862117 E hp hd mins) (by decide +kernel)
    by_cases heq127 : c = 127
    · subst c
      have h466 : p ≠ 466567 := by
        intro eq
        subst p
        exact (by decide : ¬ 127 ∣ 466567 + 1) hd
      have h468 : p ≠ 468421 := by
        intro eq
        subst p
        exact (by decide : ¬ 127 ∣ 468421 + 1) hd
      have h524 : p ≠ 524287 := by
        intro eq
        subst p
        exact (by decide : ¬ 127 ∣ 524287 + 1) hd
      exact far (N := 676147) (by decide)
        (hcut p hp (outside_core (Or.inl rfl) hd) h466 h468 h524) (by decide +kernel)
    by_cases heq241 : c = 241
    · subst c
      have eq := F3 241 (by decide) (by decide) (by decide) p hp 58321 h58321 hd (by decide)
      subst p
      decide +kernel
    by_cases heq58321 : c = 58321
    · subst c
      by_cases h466 : p = 466567
      · subst p
        decide +kernel
      have h468 : p ≠ 468421 := by
        intro eq
        subst p
        exact (by decide : ¬ 58321 ∣ 468421 + 1) hd
      have h524 : p ≠ 524287 := by
        intro eq
        subst p
        exact (by decide : ¬ 58321 ∣ 524287 + 1) hd
      exact far (N := 676147) (by decide)
        (hcut p hp (outside_core (Or.inr (Or.inl rfl)) hd) h466 h468 h524) (by decide +kernel)
    by_cases heq967 : c = 967
    · subst c
      have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      subst p
      decide +kernel
    by_cases heq1933 : c = 1933
    · subst c
      have eq := F3 1933 (by decide) (by decide) (by decide) p hp 862117 h862117 hd (by decide)
      subst p
      exact ((by decide : ¬ 1933 ≤ 223) (mins 223 (by decide) (by decide) (by decide) (by decide))).elim
    by_cases heq8191 : c = 8191
    · subst c
      have eq := F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381 hd (by decide)
      subst p
      decide +kernel
    by_cases heq16381 : c = 16381
    · subst c
      exact far (N := 720763) (by decide)
        (three_assigned_source_bounds (hP p hp).1 (hP p hp).2 (Or.inr (Or.inl rfl)) hd mins)
        (by decide +kernel)
    by_cases heq5323 : c = 5323
    · subst c
      have eq := F3 5323 (by norm_num) (by decide) (by decide) p hp 234211 h234 hd (by decide)
      subst p
      decide +kernel
    by_cases heq234211 : c = 234211
    · subst c
      by_cases h468 : p = 468421
      · subst p
        decide +kernel
      have h466 : p ≠ 466567 := by
        intro eq
        subst p
        exact (by decide : ¬ 234211 ∣ 466567 + 1) hd
      have h524 : p ≠ 524287 := by
        intro eq
        subst p
        exact (by decide : ¬ 234211 ∣ 524287 + 1) hd
      exact far (N := 676147) (by decide)
        (hcut p hp (outside_core (Or.inr (Or.inr rfl)) hd) h466 h468 h524) (by decide +kernel)
    by_cases heq117127 : c = 117127
    · subst c
      obtain ⟨r0, hsrc117, _⟩ :=
        OMA.Erdos1052Z11Source117127With862117.source_cases_of_balance
          hP hm4 he4 E h223 h1933 h5503 h862117 h58321 hcP
      have rlo : 82457407 ≤ r0 := by
        rcases hsrc117.2.2 with rfl | h
        · exact le_rfl
        · exact (by decide : 82457407 ≤ 417674881).trans h
      have eq := F3 117127 (by norm_num) (by decide) (by decide) p hp r0 hsrc117.1 hd hsrc117.2.1
      exact far (N := 82457407) (by decide) (eq.symm ▸ rlo) (by decide +kernel)
    by_cases heq131071 : c = 131071
    · subst c
      exact (hno131 hcP).elim
    by_cases heq466567 : c = 466567
    · subst c
      obtain ⟨r0, hs, _⟩ := OMA.Erdos1052Z11Source466567.source_cases_of_balance
        hP hm4 he4 E h223 h1933 h5503 h862117 h58321 hcP
      have rlo : 20528947 ≤ r0 := by
        rcases hs.2.2 with rfl | rfl | rfl | hl
        · exact le_rfl
        · decide
        · decide
        · exact (by decide : 20528947 ≤ 1663777921).trans hl
      have eq := F3 466567 (hP _ hcP).1 (by decide) (by decide) p hp r0 hs.1 hd hs.2.1
      exact far (N := 20528947) (by decide) (eq.symm ▸ rlo) (by decide +kernel)
    by_cases heq468421 : c = 468421
    · subst c
      have h := OMA.Erdos1052Z11Source468421.source468421_cases_of_balance
        hP hm4 he4 E h223 h1933 h5503 h862117 h58321 hp hd
      have hl : 20610523 ≤ p := by
        rcases h with rfl | ⟨rfl, _, _⟩ | hl
        · exact le_rfl
        · decide
        · exact (by decide : 20610523 ≤ 1670389285).trans hl
      exact far (N := 20610523) (by decide) hl (by decide +kernel)
    exact (hne (by simp only [refinedWeight, heq466567, heq468421, weight, heq3, heq5, heq31, heq61, heq7, heq223, heq862117, heq43, heq5503, heq127, heq241, heq58321, heq967, heq1933, heq8191, heq16381, heq5323, heq234211, heq117127, heq131071, if_false])).elim
  have hB : ∀ q ∈ P, W q ≤ refinedWeight q ∧ refinedWeight q ≤ B q :=
    fun q hq => refinedBounds (hP q hq).1.two_le
      (fun h => hno131 (h ▸ hq))
  obtain ⟨L, hLP, hLeaf, hmain⟩ := master_gen hP hK (by positivity : 0 < 11 ^ e) E refinedWeight hB step
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hD (p : ℕ) (hp : p ∈ L) : 1 ≤ refinedWeight p ∧ refinedWeight p ≤ B p :=
    ⟨refinedOne p (hLp p hp).1.two_le, (hB p (hLP hp)).2⟩
  have hM := mersenne_product_with524287 refinedWeight (L := M) (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have heq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (heq ▸ hqd))) (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    refinedOne
  have hZ := OMA.Erdos1052Z11FineLeaves.leaf_product refinedWeight (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    (refinedOne 43 (by decide)) (refinedOne 241 (by decide)) (refinedOne 967 (by decide))
    (refinedOne 5323 (by decide)) (refinedOne 117127 (by decide)) (refinedOne 10307263 (by decide))
  have hsplit : ∏ p ∈ L, refinedWeight p = (∏ p ∈ M, refinedWeight p) * ∏ p ∈ Z, refinedWeight p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) refinedWeight
  let C : ℚ := ((refinedWeight 3 * refinedWeight 7 * refinedWeight 31 * refinedWeight 127 * refinedWeight 8191 * refinedWeight 131071 * refinedWeight 524287) * (1073741824 / 1073741822)) *
      ((refinedWeight 43 * refinedWeight 241 * refinedWeight 967 * refinedWeight 5323 * refinedWeight 117127 * refinedWeight 10307263) * fineRemainder)
  have hMpos : 0 ≤ (refinedWeight 3 * refinedWeight 7 * refinedWeight 31 * refinedWeight 127 * refinedWeight 8191 * refinedWeight 131071 * refinedWeight 524287) * (1073741824 / 1073741822) := by
    have h3 : 0 ≤ refinedWeight 3 := zero_le_one.trans (refinedOne 3 (by decide))
    have h7 : 0 ≤ refinedWeight 7 := zero_le_one.trans (refinedOne 7 (by decide))
    have h31 : 0 ≤ refinedWeight 31 := zero_le_one.trans (refinedOne 31 (by decide))
    have h127 : 0 ≤ refinedWeight 127 := zero_le_one.trans (refinedOne 127 (by decide))
    have h8191 : 0 ≤ refinedWeight 8191 := zero_le_one.trans (refinedOne 8191 (by decide))
    have h131071 : 0 ≤ refinedWeight 131071 := zero_le_one.trans (refinedOne 131071 (by decide))
    have h524287 : 0 ≤ refinedWeight 524287 := zero_le_one.trans (refinedOne 524287 (by decide))
    positivity
  have htot : ∏ p ∈ L, refinedWeight p ≤ C := by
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
    dsimp only [C]
    decide +kernel
  exact (not_lt_of_ge (hmain.trans hcap)) hnum

/-- The balance is impossible in this core with 131071 absent, even
allowing all three small additions 466567, 468421 and 524287. -/
theorem impossible_of_balance {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14)
    (he4 : e % 4 = 2) (h13 : 13 ∉ P) (hno131 : 131071 ∉ P) (hC : core ⊆ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    False := by
  have hEq : core = OMA.Erdos1052Z11FirstAfter234211.core := by decide +kernel
  have hcut (p : ℕ) (hp : p ∈ P) (hout : p ∉ core)
      (h466 : p ≠ 466567) (h468 : p ≠ 468421) (h524 : p ≠ 524287) : 676147 ≤ p := by
    by_contra! hlo
    rcases OMA.Erdos1052Z11AllSmallAfter234211.additional_below_676147_of_balance
      hP E hm4 he4 (hEq ▸ hC) hno131 hp (hEq ▸ hout) hlo with eq | eq | eq
    · exact h466 eq
    · exact h468 eq
    · exact h524 eq
  exact exclude_of_cutoff hP hm he hm4 hm28 he4 h13
    (hC (by decide : 223 ∈ core)) (hC (by decide : 1933 ∈ core))
    (hC (by decide : 862117 ∈ core)) (hC (by decide : 5503 ∈ core))
    (hC (by decide : 16381 ∈ core)) E
    (hC (by decide : 58321 ∈ core)) hno131 (hC (by decide : 234211 ∈ core)) hcut

/-- In H1 of PR 48191, the presence of 862117 forces 131071. -/
theorem required_131071 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h1933 : 1933 ∣ n)
    (h862117 : 862117 ∣ n) : 131071 ∣ n := by
  by_contra hno131
  have h58321 := forced_58321 h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117
  have h234211 := forced_234211 h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117 hno131
  have h117127 := (forced_117127_or_131071 h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117).resolve_right hno131
  obtain ⟨h5503, h16381, h5323, h8191⟩ := forced_862117
    h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117
  obtain ⟨hz, hsimple⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzP : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hz, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzP (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have memN {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have dividesN {p : ℕ} (hp : p ∈ P) : p ∣ n := Nat.dvd_of_mem_primeFactors (memN hp)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ n.factorization 11 → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp
      (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, F7, _⟩ := facts hP hK E
  obtain ⟨h3P, h5P, _, _⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  have h61P := F7 61 (by decide) (by decide) (by decide) (sixty_one_dvd_eleven_pow_add_one he4)
  have h223P := memP (by norm_num : Nat.Prime 223) (by decide) (by decide) h223
  have h1933P := memP (by norm_num : Nat.Prime 1933) (by decide) (by decide) h1933
  have h5503P := memP (by norm_num : Nat.Prime 5503) (by decide) (by decide) h5503
  have h58321P := memP (by norm_num : Nat.Prime 58321) (by decide) (by decide) h58321
  have hC : core ⊆ P := by
    intro p hp
    simp only [core, coreList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3P
    · exact h5P
    · exact F1 7 (by decide) (by decide) (by decide) 223 h223P (by decide)
    · exact F1 31 (by decide) (by decide) (by decide) 61 h61P (by decide)
    · exact F1 43 (by decide) (by decide) (by decide) 5503 h5503P (by decide)
    · exact h61P
    · exact memP (by norm_num) (by decide) (by decide) h127
    · exact h223P
    · exact F1 241 (by decide) (by decide) (by decide) 58321 h58321P (by decide)
    · exact F1 967 (by decide) (by decide) (by decide) 1933 h1933P (by decide)
    · exact h1933P
    · exact memP (by norm_num) (by decide) (by decide) h5323
    · exact h5503P
    · exact memP (by norm_num) (by decide) (by decide) h8191
    · exact memP (by norm_num) (by decide) (by decide) h16381
    · exact h58321P
    · exact memP prime862117 (by decide) (by decide) h862117
    · exact memP (by norm_num) (by decide) (by decide) h117127
    · exact memP (by norm_num) (by decide) (by decide) h234211
  have h13P : 13 ∉ P := fun hp => h13 (dividesN hp)
  have h131P : 131071 ∉ P := fun hp => hno131 (dividesN hp)
  exact impossible_of_balance hP hm he hm4 hm28 he4 h13P h131P hC E

end OMA.Erdos1052Z11CloseWithout131071
