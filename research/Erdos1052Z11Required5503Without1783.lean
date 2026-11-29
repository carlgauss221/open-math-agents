import Erdos1052Z11Source127Without1783
import Erdos1052Z11Close166237
import Erdos1052Z11Exclude862117
import Erdos1052Z11Source43Refinement
import Erdos1052Z11ExcludeOnly524287
import Erdos1052Z11FineLeavesFirstLayer
import Batteries.Tactic.OpenPrivate
import Erdos1052Z11At166237Bounds
import Erdos1052Z11Without1783Suppliers
import Erdos1052Z11SourcesAfterSeven

namespace OMA.Erdos1052Z11Required5503Without1783

open scoped BigOperators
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
  else if p = 7 then W 7 * (W 223 * (W 9811 * B 78487))
  else if p = 223 then W 223 * (W 9811 * B 78487)
  else if p = 9811 then W 9811 * B 78487
  else if p = 43 then W 43 * (W 30271 * B 1331923)
  else if p = 127 then W 127 * B 676147
  else if p = 241 then W 241 * B 58321
  else if p = 967 then W 967 * (W 1933 * B 3726823)
  else if p = 1933 then W 1933 * B 3726823
  else if p = 8191 then W 8191 * (W 16381 * B 720763)
  else if p = 16381 then W 16381 * B 720763
  else if p = 5323 then W 5323 * B 234211
  else if p = 117127 then W 117127 * B 5153587
  else if p = 131071 then W p * B 4194271
  else if p = 30271 then W p * B 1331923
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
  by_cases h9811 : p = 9811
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
  by_cases h16381 : p = 16381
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
  by_cases h30271 : p = 30271
  · subst p
    norm_num [weight, W, B]
  have hw : weight p = B p := by
    simp only [weight, h3, h5, h31, h61, h7, h223, h9811, h43, h127, h241, h967, h1933, h8191, h16381, h5323, h117127, h131071, h30271, if_false]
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

private def source30271_factors : Array ℕ := #[0, 13, 3, 5, 23, 3, 7, 17, 3, 0, 53, 3, 19, 5, 3, 0, 11, 3, 5, 83, 3, 43]

private def checked_source30271 (k : ℕ) : Bool :=
  if 0 < k ∧ k ≠ 9 ∧ k ≠ 15 then
    let p := 60542 * k - 1
    let d := source30271_factors.getD k 0
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem source30271_rows :
    (List.range 22).all checked_source30271 = true := by
  decide +kernel

/-- A simple source of 30271 with no factor 3 in its successor is at least 1331923. -/
theorem source30271_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 30271 ∣ p + 1) (hn3 : ¬ 3 ∣ p + 1) : 1331923 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 30271)
    (two_dvd_succ (hp.odd_of_ne_two hp2)) hd
  change p + 1 = 60542 * k at hk
  have hklo : 0 < k := by omega
  have hkhi : k < 22 := by omega
  have hne9 : k ≠ 9 := by rintro rfl; exact hn3 (hk.symm ▸ (by decide : 3 ∣ 60542 * 9))
  have hne15 : k ≠ 15 := by rintro rfl; exact hn3 (hk.symm ▸ (by decide : 3 ∣ 60542 * 15))
  have hrow := List.all_eq_true.mp source30271_rows k (List.mem_range.mpr hkhi)
  have hcondition : 0 < k ∧ k ≠ 9 ∧ k ≠ 15 := ⟨hklo,hne9,hne15⟩
  have hnum : 60542 * k - 1 = p := by omega
  simp only [checked_source30271, if_pos hcondition, hnum, decide_eq_true_eq] at hrow
  exact Nat.not_prime_of_dvd_of_lt hrow.2.2 hrow.1 hrow.2.1 hp

private theorem exclude_without_5503 {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14)
    (he4 : e % 4 = 2) (h13 : 13 ∉ P) (h1783 : 1783 ∉ P)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (hno166237 : 166237 ∉ P) (hno862117 : 862117 ∉ P)
    (hno5503 : 5503 ∉ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    False := by
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, F2, F3, F4, _, _, F7, F8⟩ := facts hP hK E
  obtain ⟨_, h5P, _, h3src⟩ := setup5 hP hz (by decide) E hm4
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
  have sources223 (p : ℕ) (hp : p ∈ P) (hd : 223 ∣ p + 1) : p = 9811 ∨ 215863 ≤ p := by
    obtain ⟨⟨q, hq, _⟩, _⟩ := OMA.Erdos1052Z11Without1783.suppliers_of_balance hP hm4 hm28 he4
      h223 h1933 h1783 E
    have heq := F3 223 (by decide) (by decide) (by decide) p hp q hq.1 hd hq.2.1
    exact heq.symm ▸ hq.2.2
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
      rcases sources223 p hp hd with rfl | hlo
      · norm_num [weight]
      · exact far (N := 215863) (by decide) hlo (by norm_num [W, B, weight])
    by_cases hc9811 : c = 9811
    · subst c
      exact far (N := 78487) (by decide) (source9811_ge (hP p hp).1 (hP p hp).2 hd)
        (by norm_num [W, B, weight])
    by_cases hc43 : c = 43
    · subst c
      rcases OMA.Erdos1052Z11Source43Refinement.source43_cases hP hm4 he4 h223 E hp hd with rfl | rfl | hlo
      · exact (hno5503 hp).elim
      · norm_num [W, B, weight]
      · exact far (N := 82903) (by decide) hlo (by norm_num [W, B, weight])
    by_cases hc127 : c = 127
    · subst c
      exact far (N := 676147) (by decide)
        (OMA.Erdos1052Z11Source127Without1783.assigned_source127_ge
          hP E hm4 he4 h223 h1783 hp hd hmin)
        (by norm_num [W, B, weight])
    by_cases hc241 : c = 241
    · subst c
      have hlo := lower_bound_for_sources_of_43_and_241 hP E hm4 he4 h13 (Or.inl h223) hp (Or.inr rfl) hd
      exact far (N := 58321) (by decide) (by simpa using hlo) (by norm_num [W, B, weight])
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
      rcases source8191_cases (hP p hp).1 (hP p hp).2 hd with rfl | hlo
      · norm_num [weight]
      · exact far (N := 32763) (by decide) hlo (by norm_num [W, B, weight])
    by_cases hc16381 : c = 16381
    · subst c
      exact far (N := 720763) (by decide)
        (three_assigned_source_bounds (hP p hp).1 (hP p hp).2 (Or.inr (Or.inl rfl)) hd hm')
        (by norm_num [W, B, weight])
    by_cases hc5323 : c = 5323
    · subst c
      exact far (N := 234211) (by decide)
        (three_assigned_source_bounds (hP p hp).1 (hP p hp).2 (Or.inl rfl) hd hm')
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
    by_cases hc30271 : c = 30271
    · subst c
      have hn3 : ¬ 3 ∣ p + 1 := fun hg =>
        (by decide : ¬ 30271 ∣ 5 + 1) (h3src p hp hg ▸ hd)
      exact far (N := 1331923) (by decide) (source30271_ge (hP p hp).1 (hP p hp).2 hd hn3)
        (by norm_num [W, B, weight])
    exact (hne (by simp [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc9811, hc43, hc127, hc241,
      hc967, hc1933, hc8191, hc16381, hc5323, hc117127, hc131071, hc30271])).elim
  have hB : ∀ q ∈ P, W q ≤ weight q ∧ weight q ≤ B q := fun q hq => weight_bounds (hP q hq).1.two_le
  obtain ⟨L, hLP, hLeaf, hmain⟩ := master_gen hP hK (by positivity : 0 < 11 ^ e) E weight hB step
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hD (p : ℕ) (hp : p ∈ L) : 1 ≤ weight p ∧ weight p ≤ B p :=
    ⟨weight_one (hLp p hp).1.two_le, (hB p (hLP hp)).2⟩
  have hM := mersenne_product_with524287 weight (L := M) (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have heq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (heq ▸ hqd))) (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    (fun p hp => weight_one (p := p) hp)
  have hZ := OMA.Erdos1052Z11FineLeavesFirstLayer.leaf_product weight (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    (weight_one (by decide)) (weight_one (by decide)) (weight_one (by decide))
    (weight_one (by decide)) (weight_one (by decide)) (weight_one (by decide))
  have hsplit : ∏ p ∈ L, weight p = (∏ p ∈ M, weight p) * ∏ p ∈ Z, weight p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) weight
  let C : ℚ := ((weight 3 * weight 7 * weight 31 * weight 127 * weight 8191 * weight 131071 * weight 524287) * (1073741824 / 1073741822)) *
      ((weight 43 * weight 241 * weight 967 * weight 5323 * weight 117127 * weight 10307263) * fineRemainder)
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
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 6) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp).1) (by positivity)
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 6) * C < 2 := by decide +kernel
  exact (not_lt_of_ge (hmain.trans hcap)) hnum

/-- With 1783 absent, 5503 divides n under the hypotheses of H1 of PR 48191. -/
theorem required_5503 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h1933 : 1933 ∣ n) (h1783 : ¬ 1783 ∣ n) :
    5503 ∣ n := by
  by_contra hno
  have hno166237 := OMA.Erdos1052Z11Close166237.no166237_without1783
    h hS he he4 hm hm4 hm28 h13 h223 h1933 h1783
  have hno862117 := OMA.Erdos1052Z11Exclude862117.excludes_862117
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933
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
  exact exclude_without_5503 hP hm he hm4 hm28 he4
    (fun hp => h13 (hpd hp)) (fun hp => h1783 (hpd hp))
    (hmem (by decide) (by decide) (by decide) h223)
    (hmem (by decide) (by decide) (by decide) h1933)
    (fun hp => hno166237 (hpd hp)) (fun hp => hno862117 (hpd hp))
    (fun hp => hno (hpd hp)) E

end OMA.Erdos1052Z11Required5503Without1783
