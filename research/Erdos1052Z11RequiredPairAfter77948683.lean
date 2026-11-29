import Erdos1052Z11SecondAfter77948683
import Erdos1052Z11DeepAssignedSourcesAt77948683
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RequiredPairAfter77948683

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11AssignedSourcesAt119002003
open OMA.Erdos1052Z11DeepAssignedSourcesAt87093247
open OMA.Erdos1052Z11Source1933At77948683 (source1933_cases_at_77948683_of_balance)
open OMA.Erdos1052Z11DeepAssignedSourcesAt77948683
open OMA.Erdos1052Z11SourcesAfter10307263 (targets source_values unique_source_cases_of_balance)
open OMA.Erdos1052Z11SourceChainsAt252706303
open OMA.Erdos1052Z11WideAssignedSource493567 (assigned_source493567_cases)
open OMA.Erdos1052Z11WeightedLeavesAfter119002003LayerTwo (weighted tailBound leaf_product)
open private weightedExtras extraWeight sourceWeight from Erdos1052Z11RequiredPairAfter119002003
open private source252_ge from Erdos1052Z11Exclude252706303Minimum
open private source253_ge from Erdos1052Z11Required348372991At253755391
open private remainingSources fixedSupplier chain omitted
  from Erdos1052Z11NextUpperAfter10307263
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

open private refinedExtraWeight from Erdos1052Z11Exclude119002003Minimum

open private weight2618044087 from Erdos1052Z11Required119002003After87093247

private def weight3429742051 : ℚ := W 3429742051 * B 1756027930111
private def weight348372991 : ℚ := W 348372991 * B 178366971391
private def weight77948683 : ℚ := W 77948683 * weight3429742051
private def weight428717761 : ℚ := W 428717761 * B 219503493631
private def weight738197503 : ℚ := W 738197503 * B 377957121535

private def extraWeight779 : ℕ → ℚ
  | 77948683 => weight77948683
  | 2618044087 => weight2618044087
  | 3429742051 => weight3429742051
  | 348372991 => weight348372991
  | 428717761 => weight428717761
  | 738197503 => weight738197503
  | p => refinedExtraWeight p

private def refinedExtras : Finset ℕ :=
  insert 3429742051 (insert 77948683 (insert 2618044087
    (insert 2147477503 (insert 2147483647 (weightedExtras.erase 119002003)))))

private def specialCore : Finset ℕ :=
  {1933, 2704591, 10307263, 1331923, 7496191, 493567, 228223, 1048573}

private def refinedSourceWeight (missing252 : Bool) : ℕ → ℚ
  | 228223 => B 14956822527
  | 1048573 => refinedExtraWeight 2147477503
  | 2704591 => weight2618044087
  | 1933 => weight348372991
  | 493567 => if missing252 then B 32346406911 else refinedExtraWeight 252706303
  | c => sourceWeight false c

private def weight (missing252 : Bool) (p : ℕ) : ℚ :=
  if p ∈ refinedExtras then extraWeight779 p
  else if p ∈ coreWith103 then
    ((chain p).map W).prod *
      if (chain p).getLastD 0 ∈ remainingSources then refinedSourceWeight missing252 ((chain p).getLastD 0) else 1
  else B p

private def CheckedWeights (missing252 : Bool) : Prop :=
  (∀ p ∈ coreWith103 ∪ refinedExtras, W p ≤ weight missing252 p ∧ weight missing252 p ≤ B p) ∧
  (∀ c ∈ coreWith103, c ∉ specialCore →
    c = 5 ∨ c = 61 ∨
    (fixedSupplier c ∈ coreWith103 ∧ c ∣ fixedSupplier c + 1 ∧
      W c * weight missing252 (fixedSupplier c) ≤ weight missing252 c))

private theorem checked_weights (missing252 : Bool) : CheckedWeights missing252 := by
  unfold CheckedWeights
  cases missing252 <;> decide +kernel

private theorem weight_bounds (missing252 : Bool) {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight missing252 p ∧ weight missing252 p ≤ B p := by
  by_cases ht : p ∈ refinedExtras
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
  if missing252 then omitted.erase 77948683 else insert 253755391 (omitted.erase 77948683)

private def leafWeight (missing252 : Bool) (p : ℕ) : ℚ :=
  if p ∈ omissions missing252 then 1 else weight missing252 p

private theorem leafWeight_one (missing252 : Bool) {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight missing252 p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds missing252 hp).1

private def zBudget (missing252 : Bool) : ℚ := (∏ p ∈ weighted, leafWeight missing252 p) * tailBound

private def leafCap (missing252 : Bool) : ℚ :=
  let β := leafWeight missing252
  ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287 * β 2147483647) *
    OMA.Erdos1052Z11MersenneWeighted31.tailBound) * zBudget missing252

private theorem impossible_if_missing {m e : ℕ} {P : Finset ℕ} (missing252 : Bool)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith103 → p ≠ 77948683 → 252706303 ≤ p)
    (hMissing : if missing252 then 252706303 ∉ P else 253755391 ∉ P) : False := by
  have hLeast (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith103) : 77948683 ≤ p := by
    by_cases hp779 : p = 77948683
    · simp [hp779]
    · exact (by decide : 77948683 ≤ 252706303).trans (hFar p hp hout hp779)
  have hCap : (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) *
      leafCap missing252 < 2 := by cases missing252 <;> decide +kernel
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
    by_cases hc77948683 : c = 77948683
    · subst c
      obtain ⟨r, ⟨hr, hdr, hcase⟩, _⟩ :=
        unique_source_cases_of_balance hP E hm4 he4 hC h779 (by decide : 77948683 ∈ targets)
      obtain ⟨hSmall, hLarge, _, _, _, _⟩ := source_values
      rw [hSmall, hLarge] at hcase
      have heq := F3 77948683 (hP 77948683 h779).1 (by decide) (by decide) p hp r hr hd hdr
      rw [heq]
      rcases hcase with hsmall | hlo
      · simp only [Finset.mem_singleton] at hsmall
        rw [hsmall]
        cases missing252 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing252 <;> decide +kernel)
    by_cases hc2618044087 : c = 2618044087
    · subst c
      exact far (by decide) (assigned_source2618044087_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing252 <;> decide +kernel)
    by_cases hc3429742051 : c = 3429742051
    · subst c
      exact far (by decide) (assigned_source3429742051_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing252 <;> decide +kernel)
    by_cases hc348372991 : c = 348372991
    · subst c
      exact far (by decide) (assigned_source348372991_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing252 <;> decide +kernel)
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
      rcases source1933_cases_at_77948683_of_balance hP E hm4 he4 hC hLeast hp hd with rfl | rfl | hlo
      · exact ((by decide : ¬ 252706303 ≤ 87093247)
          (hFar 87093247 hp (by decide) (by decide))).elim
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
      rcases assigned_source2704591_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | rfl | rfl | hlo
      · exact ((by decide : ¬ 252706303 ≤ 5409181) (hFar 5409181 hp (by decide) (by decide))).elim
      · exact ((by decide : ¬ 252706303 ≤ 119002003)
          (hFar 119002003 hp (by decide) (by decide))).elim
      · cases missing252 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing252 <;> decide +kernel)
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
    by_cases hc2147477503 : c = 2147477503
    · subst c
      exact far (by decide) (assigned_source2147477503_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing252 <;> decide +kernel)
    by_cases hc2147483647 : c = 2147483647
    · subst c
      exact far (by decide) (assigned_source2147483647_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing252 <;> decide +kernel)
    by_cases hc228223 : c = 228223
    · subst c
      rcases assigned_source228223_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · exact ((by decide : ¬ 77948683 ≤ 29212543) (hLeast 29212543 hp (by decide))).elim
      · exact far (by decide) hlo (by cases missing252 <;> decide +kernel)
    by_cases hc1048573 : c = 1048573
    · subst c
      rcases assigned_source1048573_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | rfl | hlo
      · exact ((by decide : ¬ 77948683 ≤ 46137211) (hLeast 46137211 hp (by decide))).elim
      · cases missing252 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing252 <;> decide +kernel)
    by_cases hc493567 : c = 493567
    · subst c
      cases missing252
      · rcases assigned_source493567_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
        · decide +kernel
        · exact far (by decide) hlo (by decide +kernel)
      · rcases assigned_source493567_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
        · exact (hMissing hp).elim
        · exact far (by decide) hlo (by decide +kernel)
    have hExtra : c ∉ refinedExtras := by
      simp [refinedExtras, weightedExtras, hc77948683, hc2618044087, hc3429742051, hc348372991,
        hc2147477503, hc2147483647, hc453519571, hc907039141, hc1289301463,
        hc959512447, hc252706303, hc253755391, hc428717761, hc738197503]
    have hcCore : c ∈ coreWith103 := by
      by_contra hout
      exact hne (by simp only [weight, if_neg hExtra, if_neg hout])
    have hc11 : c ∉ ({11} : Finset ℕ) := by
      intro hh
      exact h11 (Finset.mem_singleton.mp hh ▸ hc)
    have hSpecial : c ∉ specialCore := by
      simp [specialCore, hc1933, hc2704591, hc10307263, hc1331923, hc7496191, hc493567, hc228223, hc1048573]
    rcases (checked_weights missing252).2 c hcCore hSpecial with
      rfl | rfl | ⟨hs, hsd, hcap⟩
    · exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    · have eq := F3 c (hP c hc).1 (hP c hc).2 hc11 p hp (fixedSupplier c) (hC hs) hd hsd
      exact eq.symm ▸ hcap
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight missing252) hBound hStep
  have hOmit : ∀ p ∈ omitted.erase 77948683, p < 252706303 ∧ p ∉ coreWith103 := by decide
  have hNotSmall (p : ℕ) (hp : p ∈ P) : p ∉ omissions missing252 := by
    have hnone : p ∉ omitted.erase 77948683 := by
      intro hh
      obtain ⟨hlt, hout⟩ := hOmit p hh
      exact (not_le_of_gt hlt) (hFar p hp hout (Finset.mem_erase.mp hh).1)
    cases missing252
    · intro hh
      rcases Finset.mem_insert.mp hh with rfl | hh
      · exact hMissing hp
      · exact hnone hh
    · exact hnone
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight missing252 p = weight missing252 p := by
    simp only [leafWeight, if_neg (hNotSmall p (hLP hp))]
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hβ (p : ℕ) (hp : p ∈ L) : 1 ≤ leafWeight missing252 p ∧ leafWeight missing252 p ≤ B p :=
    ⟨leafWeight_one missing252 (hLp p hp).1.two_le, by
      rw [hLeafEq p hp]
      exact (hBound p (hLP hp)).2⟩
  have hM := OMA.Erdos1052Z11MersenneWeighted31.leaf_product (leafWeight missing252) (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have eq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (eq ▸ hqd)))
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => leafWeight_one missing252 (p := p) hp)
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

/-- When the second exterior prime is at least 252706303, both next candidates divide the integer. -/
theorem required_pair_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith103 → p ≠ 77948683 → 252706303 ≤ p) :
    252706303 ∈ P ∧ 253755391 ∈ P := by
  constructor
  · by_contra hMissing
    exact impossible_if_missing true hP E hm4 he4 hC h779 hFar hMissing
  · by_contra hMissing
    exact impossible_if_missing false hP E hm4 he4 hC h779 hFar hMissing

end OMA.Erdos1052Z11RequiredPairAfter77948683
