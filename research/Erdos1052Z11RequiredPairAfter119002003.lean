import Erdos1052Z11NextUpperAfter119002003
import Erdos1052Z11WeightedLeavesAfter119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RequiredPairAfter119002003

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11DeepAssignedSourcesAfter10307263
  (assigned_source228223_cases)
open OMA.Erdos1052Z11AssignedSource348372991 (assigned_source_ge)
open OMA.Erdos1052Z11SourceChainsAt252706303
open OMA.Erdos1052Z11DeepSourcesFor7496191 (assigned_source493567_cases)
open OMA.Erdos1052Z11WeightedLeavesAfter119002003
  (weighted tailBound leaf_product assigned_source428717761_ge assigned_source738197503_ge)
open private source119_ge weight119 from Erdos1052Z11NextUpperAfter119002003
open private source252_ge weight252 from Erdos1052Z11Exclude252706303Minimum
open private source253_ge weight253 from Erdos1052Z11Required348372991At253755391
open private weight348 weight907 weight453 weight1289 weight959 from Erdos1052Z11Exclude252706303Minimum
open private remainingSources fixedSupplier chain no_fixed_source omitted
  from Erdos1052Z11NextUpperAfter10307263
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

private def farSources : Finset ℕ := {228223, 1048573}

private def farFloor : ℕ → ℕ
  | 228223 => 1215515697
  | 1048573 => 2147477503
  | _ => 119002003

private theorem farFloor_ge {p c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hLeast : ∀ p ∈ P, p ∉ coreWith103 → 119002003 ≤ p)
    (hp : p ∈ P) (hc : c ∈ farSources) (hd : c ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) :
    farFloor c ≤ p := by
  have hcRemain : c ∈ remainingSources := (by decide : farSources ⊆ remainingSources) hc
  have hLo := hLeast p hp (fun hpC => no_fixed_source c hcRemain p hpC hd)
  simp only [farSources, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · rcases assigned_source228223_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
    · exact ((by decide : ¬ 119002003 ≤ 29212543) hLo).elim
    · exact hlo
  · rcases OMA.Erdos1052Z11WideSource1048573At493567Third.assigned_source1048573_cases
      (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
    · exact ((by decide : ¬ 119002003 ≤ 46137211) hLo).elim
    · exact hlo

private def weight428 : ℚ := W 428717761 * B 13718968351
private def weight738 : ℚ := W 738197503 * B 23622320095

private def extraWeight : ℕ → ℚ
  | 348372991 => weight348
  | 119002003 => weight119
  | 453519571 => weight453
  | 907039141 => weight907
  | 1289301463 => weight1289
  | 959512447 => weight959
  | 252706303 => weight252
  | 253755391 => weight253
  | 428717761 => weight428
  | 738197503 => weight738
  | p => B p

private def weightedExtras : Finset ℕ :=
  {119002003, 348372991, 453519571, 907039141, 1289301463, 959512447,
    252706303, 253755391, 428717761, 738197503}

private def specialCore : Finset ℕ := {1933, 2704591, 10307263, 1331923, 7496191, 493567}

private def sourceWeight (missing252 : Bool) : ℕ → ℚ
  | 1933 => weight348
  | 2704591 => weight119
  | 10307263 => weight453
  | 1331923 => weight1289
  | 7496191 => weight959
  | 493567 => if missing252 then B 2021650431 else weight252
  | c => B (farFloor c)

private def weight (missing252 : Bool) (p : ℕ) : ℚ :=
  if p ∈ weightedExtras then extraWeight p
  else if p ∈ coreWith103 then
    ((chain p).map W).prod *
      if (chain p).getLastD 0 ∈ remainingSources then sourceWeight missing252 ((chain p).getLastD 0) else 1
  else B p

private def CheckedWeights (missing252 : Bool) : Prop :=
  (∀ p ∈ coreWith103 ∪ weightedExtras, W p ≤ weight missing252 p ∧ weight missing252 p ≤ B p) ∧
  (∀ c ∈ coreWith103, c ∉ specialCore →
    c = 5 ∨ c = 61 ∨
    (c ∈ farSources ∧ W c * B (farFloor c) ≤ weight missing252 c) ∨
    (fixedSupplier c ∈ coreWith103 ∧ c ∣ fixedSupplier c + 1 ∧
      W c * weight missing252 (fixedSupplier c) ≤ weight missing252 c))

private theorem checked_weights (missing252 : Bool) : CheckedWeights missing252 := by
  unfold CheckedWeights
  cases missing252 <;> decide +kernel

private theorem weight_bounds (missing252 : Bool) {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight missing252 p ∧ weight missing252 p ≤ B p := by
  by_cases ht : p ∈ weightedExtras
  · exact (checked_weights missing252).1 p (Finset.mem_union_right _ ht)
  · by_cases hcore : p ∈ coreWith103
    · exact (checked_weights missing252).1 p (Finset.mem_union_left _ hcore)
    · rw [weight, if_neg ht, if_neg hcore]
      exact ⟨one_add_le_B hp, le_rfl⟩

private theorem far {missing252 : Bool} {p c N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight missing252 c) : W c * weight missing252 p ≤ weight missing252 c :=
  (mul_le_mul_of_nonneg_left ((weight_bounds missing252 (hN.trans hp)).2.trans (B_anti hN hp))
    (zero_le_one.trans (weight_one c))).trans hcap

private def omissions (missing252 : Bool) : Finset ℕ :=
  if missing252 then omitted else insert 253755391 omitted

private def leafWeight (missing252 : Bool) (p : ℕ) : ℚ :=
  if p ∈ omissions missing252 then 1 else weight missing252 p

private theorem leafWeight_one (missing252 : Bool) {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight missing252 p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds missing252 hp).1

private def zBudget (missing252 : Bool) : ℚ :=
  (∏ p ∈ weighted, leafWeight missing252 p) * tailBound

private def leafCap (missing252 : Bool) : ℚ :=
  let β := leafWeight missing252
  ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
    OMA.Erdos1052Z11MersenneTailAfterThirtyOne.tailBound) * zBudget missing252

private theorem impossible_if_missing {m e : ℕ} {P : Finset ℕ} (missing252 : Bool)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h119 : 119002003 ∈ P)
    (hLeast : ∀ p ∈ P, p ∉ coreWith103 → 119002003 ≤ p)
    (hSource1933 : ∀ p ∈ P, 1933 ∣ p + 1 → p = 348372991 ∨ 2100000000 ≤ p)
    (hMissing : if missing252 then 252706303 ∉ P else 253755391 ∉ P) : False := by
  have hCap : (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) * leafCap missing252 < 2 := by
    cases missing252 <;> decide +kernel
  have hZPos : 0 ≤ zBudget missing252 := by cases missing252 <;> decide +kernel
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, F4, _, _, _, F8⟩ := facts hP hK E
  have h5d : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h61d := sixty_one_dvd_eleven_pow_add_one he4
  have h11 : 11 ∉ P := by
    intro hp
    have h3 := (setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4).2.2.2
    exact (by decide : (11 : ℕ) ≠ 5) (h3 11 hp (by decide))
  have hsubset := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q + 1) hC
  have hTwo : 2 ^ 99 ∣ ∏ q ∈ coreWith103, (q + 1) := by decide +kernel
  have hEleven : 11 ^ 19 ∣ ∏ q ∈ coreWith103, (q + 1) := by decide +kernel
  obtain ⟨hm, he⟩ := valuation_lower_bounds_of_balance hP E h11
    (hTwo.trans hsubset) (hEleven.trans hsubset)
  have hBound (p : ℕ) (hp : p ∈ P) : W p ≤ weight missing252 p ∧ weight missing252 p ≤ B p :=
    weight_bounds missing252 (hP p hp).1.two_le
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight missing252 c ≠ B c → W c * weight missing252 p ≤ weight missing252 c := by
    intro p hp c hc hd hmin hne
    by_cases hc119002003 : c = 119002003
    · subst c
      exact far (by decide) (source119_ge hP E hm4 he4 hC h119 hp hd) (by cases missing252 <;> decide +kernel)
    by_cases hc348372991 : c = 348372991
    · subst c
      exact far (by decide) (assigned_source_ge (hP p hp).1 (hP p hp).2 hd hmin) (by cases missing252 <;> decide +kernel)
    by_cases hc907039141 : c = 907039141
    · subst c
      exact far (by decide) (assigned_source907039141_ge (hP p hp).1 (hP p hp).2 hd hmin) (by cases missing252 <;> decide +kernel)
    by_cases hc1289301463 : c = 1289301463
    · subst c
      exact far (by decide) (assigned_source1289301463_ge (hP p hp).1 (hP p hp).2 hd hmin) (by cases missing252 <;> decide +kernel)
    by_cases hc959512447 : c = 959512447
    · subst c
      exact far (by decide) (assigned_source959512447_ge (hP p hp).1 (hP p hp).2 hd hmin) (by cases missing252 <;> decide +kernel)
    by_cases hc453519571 : c = 453519571
    · subst c
      rcases assigned_source453519571_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases missing252 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing252 <;> decide +kernel)
    by_cases hc1933 : c = 1933
    · subst c
      rcases hSource1933 p hp hd with rfl | hlo
      · cases missing252 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing252 <;> decide +kernel)
    by_cases hc10307263 : c = 10307263
    · subst c
      rcases assigned_source10307263_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases missing252 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing252 <;> decide +kernel)
    by_cases hc1331923 : c = 1331923
    · subst c
      rcases assigned_source1331923_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases missing252 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing252 <;> decide +kernel)
    by_cases hc7496191 : c = 7496191
    · subst c
      rcases assigned_source7496191_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases missing252 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing252 <;> decide +kernel)
    by_cases hc2704591 : c = 2704591
    · subst c
      have eq := F3 2704591 (hP 2704591 hc).1 (by decide) (by decide) p hp 119002003 h119 hd
        (by decide)
      rw [eq]
      cases missing252 <;> decide +kernel
    by_cases hc252706303 : c = 252706303
    · subst c
      exact far (by decide) (source252_ge hP E hm4 he4 hC hc hp hd)
        (by cases missing252 <;> decide +kernel)
    by_cases hc253755391 : c = 253755391
    · subst c
      exact far (by decide) (source253_ge hP E hm4 he4 hC hc hp hd)
        (by cases missing252 <;> decide +kernel)
    by_cases hc428717761 : c = 428717761
    · subst c
      exact far (by decide) (assigned_source428717761_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing252 <;> decide +kernel)
    by_cases hc738197503 : c = 738197503
    · subst c
      exact far (by decide) (assigned_source738197503_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing252 <;> decide +kernel)
    by_cases hc493567 : c = 493567
    · subst c
      rcases assigned_source493567_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases missing252 with
        | false => decide +kernel
        | true => exact (hMissing hp).elim
      · exact far (by decide) hlo (by cases missing252 <;> decide +kernel)
    have hExtra : c ∉ weightedExtras := by
      simp [weightedExtras, hc119002003, hc348372991, hc453519571, hc907039141,
        hc1289301463, hc959512447, hc252706303, hc253755391, hc428717761, hc738197503]
    have hcCore : c ∈ coreWith103 := by
      by_contra hout
      exact hne (by simp only [weight, if_neg hExtra, if_neg hout])
    have hc11 : c ∉ ({11} : Finset ℕ) := by
      intro hh
      exact h11 (Finset.mem_singleton.mp hh ▸ hc)
    have hSpecial : c ∉ specialCore := by
      simp [specialCore, hc1933, hc2704591, hc10307263, hc1331923, hc7496191, hc493567]
    rcases (checked_weights missing252).2 c hcCore hSpecial with
      rfl | rfl | ⟨hremain, hcap⟩ | ⟨hs, hsd, hcap⟩
    · exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    · have hFloor : ∀ c ∈ farSources, 2 ≤ farFloor c := by decide
      exact far (hFloor c hremain) (farFloor_ge hP hLeast hp hremain hd hmin) hcap
    · have eq := F3 c (hP c hc).1 (hP c hc).2 hc11 p hp (fixedSupplier c) (hC hs) hd hsd
      exact eq.symm ▸ hcap
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight missing252) hBound hStep
  have hOmit : ∀ p ∈ omitted, p ≤ 77948683 ∧ p ∉ coreWith103 := by decide
  have hNotSmall (p : ℕ) (hp : p ∈ P) : p ∉ omitted := by
    intro hh
    obtain ⟨hle, hout⟩ := hOmit p hh
    exact (not_le_of_gt (hle.trans_lt (by decide))) (hLeast p hp hout)
  have hNotOmitted (p : ℕ) (hp : p ∈ P) : p ∉ omissions missing252 := by
    cases missing252 with
    | true => exact hNotSmall p hp
    | false =>
      intro h
      change p ∈ insert 253755391 omitted at h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hMissing hp
      · exact hNotSmall p hp h
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight missing252 p = weight missing252 p := by
    simp only [leafWeight, if_neg (hNotOmitted p (hLP hp))]
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hβ (p : ℕ) (hp : p ∈ L) : 1 ≤ leafWeight missing252 p ∧ leafWeight missing252 p ≤ B p :=
    ⟨leafWeight_one missing252 (hLp p hp).1.two_le, by
      rw [hLeafEq p hp]
      exact (hBound p (hLP hp)).2⟩
  have hM := OMA.Erdos1052Z11MersenneTailAfterThirtyOne.leaf_product (leafWeight missing252) (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have eq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (eq ▸ hqd)))
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => leafWeight_one missing252 (p := p) hp)
    (by cases missing252 <;> decide +kernel)
  have hZ := leaf_product (leafWeight missing252) (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => leafWeight_one missing252 hp)
  have hsplit : ∏ p ∈ L, leafWeight missing252 p =
      (∏ p ∈ M, leafWeight missing252 p) * ∏ p ∈ Z, leafWeight missing252 p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) (leafWeight missing252)
  have hconvert : ∏ p ∈ L, weight missing252 p = ∏ p ∈ L, leafWeight missing252 p :=
    Finset.prod_congr rfl (fun p hp => (hLeafEq p hp).symm)
  have htot : ∏ p ∈ L, weight missing252 p ≤ leafCap missing252 := by
    rw [hconvert, hsplit]
    have hNonnegM : 0 ≤ ∏ p ∈ M, leafWeight missing252 p :=
      Finset.prod_nonneg fun p hp => zero_le_one.trans (hβ p (Finset.mem_filter.mp hp).1).1
    exact (mul_le_mul_of_nonneg_left hZ hNonnegM).trans (mul_le_mul_of_nonneg_right hM hZPos)
  have hratio : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    rw [add_div, div_self (by positivity : (11 : ℚ) ^ e ≠ 0)]
    exact add_comm _ _
  rw [hratio] at hmain
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 99 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 19 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans ((weight_one p).trans (hBound p (hLP hp)).1))
    (by positivity)
  exact (not_lt_of_ge (hmain.trans hcap)) hCap

/-- The branch with 119002003 as its first exterior prime requires 252706303. -/
theorem required_252706303_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P) (h119 : 119002003 ∈ P)
    (hLeast : ∀ p ∈ P, p ∉ coreWith103 → 119002003 ≤ p)
    (hSource1933 : ∀ p ∈ P, 1933 ∣ p + 1 → p = 348372991 ∨ 2100000000 ≤ p) :
    252706303 ∈ P := by
  by_contra hMissing
  exact impossible_if_missing true hP E hm4 he4 hC h119 hLeast hSource1933 hMissing

/-- The branch with 119002003 as its first exterior prime requires 253755391. -/
theorem required_253755391_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P) (h119 : 119002003 ∈ P)
    (hLeast : ∀ p ∈ P, p ∉ coreWith103 → 119002003 ≤ p)
    (hSource1933 : ∀ p ∈ P, 1933 ∣ p + 1 → p = 348372991 ∨ 2100000000 ≤ p) :
    253755391 ∈ P := by
  by_contra hMissing
  exact impossible_if_missing false hP E hm4 he4 hC h119 hLeast hSource1933 hMissing

end OMA.Erdos1052Z11RequiredPairAfter119002003
