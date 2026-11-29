import Erdos1052Z11ExtraBelow676147
import Erdos1052Z11AllSmallAfter234211
import Erdos1052Z11ExcludeOnly524287
import Erdos1052Z11Source466567
import Erdos1052Z11Source468421
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CloseWithout117127

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11At166237Bounds (three_assigned_source_bounds)
open OMA.Erdos1052Z11FineLeaves (fineRemainder)
open OMA.Erdos1052Z11Shared5503Source (assigned_source5503_ge)
open OMA.Erdos1052Z11UniqueSource862117 (lower_bound)
open private W B assigned131071_ge from Erdos1052Z11Force58321With862117
open private weight weight_bounds weight_one weight_le_B outside_core from Erdos1052Z11ExtraBelow676147
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- Replace 117127 by 131071 in the 19-prime core. -/
def core : Finset ℕ := insert 131071 (OMA.Erdos1052Z11ExtraBelow676147.core.erase 117127)

private theorem outside_swapped_core {p q : ℕ} (hq : q = 127 ∨ q = 58321 ∨ q = 234211)
    (hd : q ∣ p + 1) : p ∉ core := by
  intro hp
  simp only [core, Finset.mem_insert, Finset.mem_erase] at hp
  rcases hp with rfl | ⟨_, h⟩
  · rcases hq with rfl | rfl | rfl
    · exact (by decide : ¬ 127 ∣ 131071 + 1) hd
    · exact (by decide : ¬ 58321 ∣ 131071 + 1) hd
    · exact (by decide : ¬ 234211 ∣ 131071 + 1) hd
  · exact outside_core hq hd h

private def refinedWeight (p : ℕ) : ℚ :=
  if p = 117127 then 1
  else if p = 131071 then W p * B 4194271
  else if p = 466567 then W p * B 20528947
  else if p = 468421 then W p * B 20610523
  else weight p

private theorem refinedBounds {p : ℕ} (hp : 2 ≤ p) (hno117 : p ≠ 117127) :
    W p ≤ refinedWeight p ∧ refinedWeight p ≤ B p := by
  by_cases h131 : p = 131071
  · subst p
    decide +kernel
  by_cases h466 : p = 466567
  · subst p
    decide +kernel
  by_cases h468 : p = 468421
  · subst p
    decide +kernel
  simpa only [refinedWeight, hno117, h131, h466, h468, if_false] using weight_bounds hp h131

private theorem refinedOne (p : ℕ) (hp : 2 ≤ p) : 1 ≤ refinedWeight p := by
  by_cases h117 : p = 117127
  · subst p
    decide +kernel
  by_cases h131 : p = 131071
  · subst p
    decide +kernel
  by_cases h466 : p = 466567
  · subst p
    decide +kernel
  by_cases h468 : p = 468421
  · subst p
    decide +kernel
  simpa only [refinedWeight, h117, h131, h466, h468, if_false] using weight_one p hp

private theorem refinedLeB {p : ℕ} (hp : 2 ≤ p) : refinedWeight p ≤ B p := by
  by_cases h117 : p = 117127
  · subst p
    decide +kernel
  by_cases h131 : p = 131071
  · subst p
    decide +kernel
  by_cases h466 : p = 466567
  · subst p
    decide +kernel
  by_cases h468 : p = 468421
  · subst p
    decide +kernel
  simpa only [refinedWeight, h117, h131, h466, h468, if_false] using weight_le_B hp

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
    (h58321 : 58321 ∈ P) (hno117 : 117127 ∉ P) (h234 : 234211 ∈ P)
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
        (hcut p hp (outside_swapped_core (Or.inl rfl) hd) h466 h468 h524) (by decide +kernel)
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
        (hcut p hp (outside_swapped_core (Or.inr (Or.inl rfl)) hd) h466 h468 h524) (by decide +kernel)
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
        (hcut p hp (outside_swapped_core (Or.inr (Or.inr rfl)) hd) h466 h468 h524) (by decide +kernel)
    by_cases heq117127 : c = 117127
    · subst c
      exact (hno117 hcP).elim
    by_cases heq131071 : c = 131071
    · subst c
      exact far (N := 4194271) (by decide)
        (assigned131071_ge (hP p hp).1 (hP p hp).2 hd mins) (by decide +kernel)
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
      (fun h => hno117 (h ▸ hq))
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

/-- The swapped core is impossible when its only simple additions
below 676147 are among 466567, 468421 and 524287. -/
theorem impossible_of_balance_with_cutoff {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14)
    (he4 : e % 4 = 2) (h13 : 13 ∉ P) (hno117 : 117127 ∉ P) (hC : core ⊆ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hcut : ∀ p ∈ P, p ∉ core → p ≠ 466567 → p ≠ 468421 → p ≠ 524287 → 676147 ≤ p) :
    False := by
  exact exclude_of_cutoff hP hm he hm4 hm28 he4 h13
    (hC (by decide : 223 ∈ core)) (hC (by decide : 1933 ∈ core))
    (hC (by decide : 862117 ∈ core)) (hC (by decide : 5503 ∈ core))
    (hC (by decide : 16381 ∈ core)) E
    (hC (by decide : 58321 ∈ core)) hno117 (hC (by decide : 234211 ∈ core)) hcut

end OMA.Erdos1052Z11CloseWithout117127
