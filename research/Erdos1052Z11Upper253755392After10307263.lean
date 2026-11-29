import Erdos1052Z11NextUpperAfter10307263
import Erdos1052Z11FineLeavesWithout253755391And428717761
import Erdos1052Z11DeepAssignedSourcesAfter10307263
import Erdos1052Z11WideSource1048573At493567Third
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Upper253755392After10307263

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11NextUpperAfter7496191 (assigned_source7496191_ge)
open OMA.Erdos1052Z11DeepSourcesFor7496191
  (assigned_source493567_cases assigned_source1331923_ge)
open OMA.Erdos1052Z11DeepAssignedSourcesAfter10307263
open private remainingSources fixedSupplier chain no_fixed_source omitted zBudget CheckedLeaves
  from Erdos1052Z11NextUpperAfter10307263
open private assigned_large_source_ge from Erdos1052Z11CloseWithout228223At240283
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

private def sourceFloor : ℕ → ℕ
  | 1933 => 348372991
  | 228223 => 1215515697
  | 493567 => 2021650431
  | 1048573 => 2147477503
  | 1331923 => 1289301463
  | 2704591 => 2618044087
  | 7496191 => 959512447
  | 10307263 => 453519571
  | _ => 253755392

private theorem sourceFloor_ge {m e p c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreWith103 ⊆ P) (hFar : ∀ p ∈ P, p ∉ coreWith103 → 253755392 ≤ p)
    (hp : p ∈ P) (hc : c ∈ remainingSources) (hd : c ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) :
    sourceFloor c ≤ p := by
  have hLo := hFar p hp (fun hpC => no_fixed_source c hc p hpC hd)
  simp only [remainingSources, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact assigned_source1933_ge_of_far hP E hC hFar hp hd hmin
  · rcases assigned_source228223_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
    · exact ((by decide : ¬ 253755392 ≤ 29212543) hLo).elim
    · exact hlo
  · rcases assigned_source493567_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
    · exact ((by decide : ¬ 253755392 ≤ 252706303) hLo).elim
    · exact hlo
  · rcases OMA.Erdos1052Z11WideSource1048573At493567Third.assigned_source1048573_cases
      (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
    · exact ((by decide : ¬ 253755392 ≤ 46137211) hLo).elim
    · exact hlo
  · exact assigned_source1331923_ge (hP p hp).1 (hP p hp).2 hd hmin
  · rcases assigned_source2704591_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | rfl | hlo
    · exact ((by decide : ¬ 253755392 ≤ 5409181) hLo).elim
    · exact ((by decide : ¬ 253755392 ≤ 119002003) hLo).elim
    · exact hlo
  · exact assigned_source7496191_ge (hP p hp).1 (hP p hp).2 hd hmin
  · exact assigned_large_source_ge (hP p hp).1 (hP p hp).2 (Or.inr rfl) hd
      (fun q hq hq2 hq11 hqd => hmin q hq hq2 (by simpa using hq11) hqd)

private def weight (p : ℕ) : ℚ :=
  if p ∈ coreWith103 then
    ((chain p).map W).prod *
      if (chain p).getLastD 0 ∈ remainingSources then B (sourceFloor ((chain p).getLastD 0)) else 1
  else B p

private def CheckedWeights : Prop :=
  (∀ c ∈ coreWith103, W c ≤ weight c ∧ weight c ≤ B c) ∧
  (∀ c ∈ coreWith103,
    c = 5 ∨ c = 61 ∨
    (c ∈ remainingSources ∧ W c * B (sourceFloor c) ≤ weight c) ∨
    (fixedSupplier c ∈ coreWith103 ∧ c ∣ fixedSupplier c + 1 ∧
      W c * weight (fixedSupplier c) ≤ weight c))

private theorem checked_weights : CheckedWeights := by
  unfold CheckedWeights
  decide +kernel

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight p ∧ weight p ≤ B p := by
  by_cases hcore : p ∈ coreWith103
  · exact checked_weights.1 p hcore
  · rw [weight, if_neg hcore]
    exact ⟨one_add_le_B hp, le_rfl⟩

private def leafWeight (p : ℕ) : ℚ := if p ∈ omitted then 1 else weight p

private theorem leafWeight_one {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds hp).1

private def leafCap (T : ℚ) : ℚ :=
  let β := leafWeight
  ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
    (1073741824 / 1073741822)) * zBudget T β

private theorem impossible_all_further_far {m e : ℕ} {T : ℚ} {P : Finset ℕ}
    (hLeaves : CheckedLeaves 253755392 T)
    (hCap : (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) * leafCap T < 2)
    (hZPos : 0 ≤ zBudget T leafWeight)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith103 → 253755392 ≤ p) : False := by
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
  have hBound (p : ℕ) (hp : p ∈ P) : W p ≤ weight p ∧ weight p ≤ B p :=
    weight_bounds (hP p hp).1.two_le
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ B c → W c * weight p ≤ weight c := by
    intro p hp c hc hd hmin hne
    have hcCore : c ∈ coreWith103 := by
      by_contra hout
      exact hne (by simp only [weight, if_neg hout])
    have hc11 : c ∉ ({11} : Finset ℕ) := by
      intro hh
      exact h11 (Finset.mem_singleton.mp hh ▸ hc)
    rcases checked_weights.2 c hcCore with rfl | rfl | ⟨hremain, hcap⟩ | ⟨hs, hsd, hcap⟩
    · exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    · have hFloor : ∀ c ∈ remainingSources, 2 ≤ sourceFloor c := by decide
      have hpFloor := sourceFloor_ge hP E hC hFar hp hremain hd hmin
      have hpBound := (hBound p hp).2.trans (B_anti (hFloor c hremain) hpFloor)
      exact (mul_le_mul_of_nonneg_left hpBound (zero_le_one.trans (weight_one c))).trans hcap
    · have eq := F3 c (hP c hc).1 (hP c hc).2 hc11 p hp (fixedSupplier c) (hC hs) hd hsd
      exact eq.symm ▸ hcap
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight) hBound hStep
  have hOmit : ∀ p ∈ omitted, p ≤ 77948683 ∧ p ∉ coreWith103 := by decide
  have hNotOmitted (p : ℕ) (hp : p ∈ P) : p ∉ omitted := by
    intro hh
    obtain ⟨hle, hout⟩ := hOmit p hh
    exact (not_le_of_gt (hle.trans_lt (by decide))) (hFar p hp hout)
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight p = weight p := by
    simp only [leafWeight, if_neg (hNotOmitted p (hLP hp))]
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hβ (p : ℕ) (hp : p ∈ L) : 1 ≤ leafWeight p ∧ leafWeight p ≤ B p :=
    ⟨leafWeight_one (hLp p hp).1.two_le, by
      rw [hLeafEq p hp]
      exact (hBound p (hLP hp)).2⟩
  have hM := mersenne_product_with524287 leafWeight (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have eq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (eq ▸ hqd)))
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => leafWeight_one (p := p) hp)
  have hZ := hLeaves leafWeight Z
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => hFar p (hLP (Finset.mem_filter.mp hp).1))
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
  have hsplit : ∏ p ∈ L, leafWeight p =
      (∏ p ∈ M, leafWeight p) * ∏ p ∈ Z, leafWeight p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) leafWeight
  have hconvert : ∏ p ∈ L, weight p = ∏ p ∈ L, leafWeight p :=
    Finset.prod_congr rfl (fun p hp => (hLeafEq p hp).symm)
  have htot : ∏ p ∈ L, weight p ≤ leafCap T := by
    rw [hconvert, hsplit]
    have hNonnegM : 0 ≤ ∏ p ∈ M, leafWeight p :=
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

private def tailBound : ℚ :=
  B 428717761 * OMA.Erdos1052Z11FineLeavesWithout253755391And428717761.tailBound

private theorem checked_leaves : CheckedLeaves 253755392 tailBound := by
  intro β L hLp hform hβ hOutside h43 h241 h967 h5323 h117127 h10307263 h7496191 h77948683
  have hNo253 : 253755391 ∉ L := by
    intro hp
    exact (by decide : ¬ 253755392 ≤ 253755391) (hOutside 253755391 hp (by decide))
  let L' := L.erase 428717761
  have hSub : L' ⊆ L := Finset.erase_subset _ _
  have hNo253' : 253755391 ∉ L' := fun hp => hNo253 (hSub hp)
  have hNo428' : 428717761 ∉ L' := Finset.notMem_erase _ _
  have hBound := OMA.Erdos1052Z11FineLeavesWithout253755391And428717761.leaf_product
    β (L := L') (fun p hp => hLp p (hSub hp)) (fun p hp => hform p (hSub hp))
    (fun p hp => hβ p (hSub hp)) hNo253' hNo428' h43 h241 h967 h5323 h117127
    h10307263 h7496191 h77948683
  change (∏ p ∈ L', β p) ≤
    zBudget OMA.Erdos1052Z11FineLeavesWithout253755391And428717761.tailBound β at hBound
  have hPos : 0 ≤ ∏ p ∈ L', β p :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (hβ p (hSub hp)).1
  have hWeighted : (∏ p ∈ L, β p) ≤
      B 428717761 * zBudget OMA.Erdos1052Z11FineLeavesWithout253755391And428717761.tailBound β := by
    by_cases hp : 428717761 ∈ L
    · rw [← Finset.mul_prod_erase _ _ hp]
      exact mul_le_mul (hβ 428717761 hp).2 hBound hPos (by decide +kernel)
    · have hEq : L' = L := Finset.erase_eq_of_notMem hp
      rw [hEq] at hBound hPos
      exact hBound.trans (by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right (by decide +kernel : 1 ≤ B 428717761) (hPos.trans hBound)))
  convert hWeighted using 1
  simp only [tailBound, zBudget]
  ring

/-- The core with 10307263 requires a further prime at most 253755391. -/
theorem further_prime_lt_253755392_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P) :
    ∃ p ∈ P, p ∉ coreWith103 ∧ p < 253755392 := by
  by_contra! hFar
  exact impossible_all_further_far checked_leaves (by decide +kernel) (by decide +kernel)
    hP E hm4 he4 hC hFar

end OMA.Erdos1052Z11Upper253755392After10307263
