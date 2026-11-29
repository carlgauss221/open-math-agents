import Erdos1052Z11Exclude253755391Minimum
import Erdos1052Z11SourceChainsAt252706303
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Exclude252706303Minimum

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11DeepAssignedSourcesAfter10307263
  (assigned_source228223_cases assigned_source2704591_cases)
open OMA.Erdos1052Z11AssignedSource348372991 (assigned_source_ge)
open OMA.Erdos1052Z11SourceChainsAt252706303
open OMA.Erdos1052Z11SourcesAfter10307263
  (targets smallSources largeSourceBound other_source_values unique_source_cases_of_balance)
open private source253_ge weight253 weightedTailBound from Erdos1052Z11Required348372991At253755391
open private tailBound checked_leaves from Erdos1052Z11Upper253755392After10307263
open private remainingSources fixedSupplier chain no_fixed_source omitted zBudget CheckedLeaves
  from Erdos1052Z11NextUpperAfter10307263
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

private def farSources : Finset ℕ := {228223, 1048573, 2704591}

private def farFloor : ℕ → ℕ
  | 228223 => 1215515697
  | 1048573 => 2147477503
  | 2704591 => 2618044087
  | _ => 252706303

private theorem farFloor_ge {p c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hFar : ∀ p ∈ P, p ∉ coreWith103 → 252706303 ≤ p)
    (hp : p ∈ P) (hc : c ∈ farSources) (hd : c ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) :
    farFloor c ≤ p := by
  have hcRemain : c ∈ remainingSources := (by decide : farSources ⊆ remainingSources) hc
  have hLo := hFar p hp (fun hpC => no_fixed_source c hcRemain p hpC hd)
  simp only [farSources, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · rcases assigned_source228223_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
    · exact ((by decide : ¬ 252706303 ≤ 29212543) hLo).elim
    · exact hlo
  · rcases OMA.Erdos1052Z11WideSource1048573At493567Third.assigned_source1048573_cases
      (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
    · exact ((by decide : ¬ 252706303 ≤ 46137211) hLo).elim
    · exact hlo
  · rcases assigned_source2704591_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | rfl | hlo
    · exact ((by decide : ¬ 252706303 ≤ 5409181) hLo).elim
    · exact ((by decide : ¬ 252706303 ≤ 119002003) hLo).elim
    · exact hlo

private theorem source252_ge {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h252 : 252706303 ∈ P) (hp : p ∈ P) (hd : 252706303 ∣ p + 1) :
    517542508543 ≤ p := by
  obtain ⟨r, ⟨hr, hdr, hrCase⟩, _⟩ :=
    unique_source_cases_of_balance hP E hm4 he4 hC h252 (by decide : 252706303 ∈ targets)
  rw [other_source_values.1, other_source_values.2.1] at hrCase
  have hKnown := hrCase.resolve_left (by simp)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  have heq := (facts hP hK E).2.2.1 252706303 (hP 252706303 h252).1
    (by decide) (by decide) p hp r hr hd hdr
  exact heq.symm ▸ hKnown

private def weight348 : ℚ := W 348372991 * B 11147935711
private def weight252 : ℚ := W 252706303 * B 517542508543
private def weight907 : ℚ := W 907039141 * B 116101010047
private def weight453 : ℚ := W 453519571 * weight907
private def weight1289 : ℚ := W 1289301463 * B 165030587263
private def weight959 : ℚ := W 959512447 * B 122817593215

private def extraWeight : ℕ → ℚ
  | 253755391 => weight253
  | 348372991 => weight348
  | 252706303 => weight252
  | 453519571 => weight453
  | 907039141 => weight907
  | 1289301463 => weight1289
  | 959512447 => weight959
  | p => B p

private def weightedExtras : Finset ℕ :=
  {253755391, 348372991, 252706303, 453519571, 907039141, 1289301463, 959512447}

private def specialCore : Finset ℕ := {1933, 493567, 10307263, 1331923, 7496191}

private def sourceWeight : ℕ → ℚ
  | 1933 => weight348
  | 493567 => weight252
  | 10307263 => weight453
  | 1331923 => weight1289
  | 7496191 => weight959
  | c => B (farFloor c)

private def weight (p : ℕ) : ℚ :=
  if p ∈ weightedExtras then extraWeight p
  else if p ∈ coreWith103 then
    ((chain p).map W).prod *
      if (chain p).getLastD 0 ∈ remainingSources then sourceWeight ((chain p).getLastD 0) else 1
  else B p

private def CheckedWeights : Prop :=
  (∀ p ∈ coreWith103 ∪ weightedExtras, W p ≤ weight p ∧ weight p ≤ B p) ∧
  (∀ c ∈ coreWith103, c ∉ specialCore →
    c = 5 ∨ c = 61 ∨
    (c ∈ farSources ∧ W c * B (farFloor c) ≤ weight c) ∨
    (fixedSupplier c ∈ coreWith103 ∧ c ∣ fixedSupplier c + 1 ∧
      W c * weight (fixedSupplier c) ≤ weight c))

private theorem checked_weights : CheckedWeights := by
  unfold CheckedWeights
  decide +kernel

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight p ∧ weight p ≤ B p := by
  by_cases ht : p ∈ weightedExtras
  · exact checked_weights.1 p (Finset.mem_union_right _ ht)
  · by_cases hcore : p ∈ coreWith103
    · exact checked_weights.1 p (Finset.mem_union_left _ hcore)
    · rw [weight, if_neg ht, if_neg hcore]
      exact ⟨one_add_le_B hp, le_rfl⟩

private theorem far {p c N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight c) : W c * weight p ≤ weight c :=
  (mul_le_mul_of_nonneg_left ((weight_bounds (hN.trans hp)).2.trans (B_anti hN hp))
    (zero_le_one.trans (weight_one c))).trans hcap

private theorem checked_shapes (a : Fin 28) :
    (List.range 9).all (fun b =>
      let p := 2 ^ (a : ℕ) * 11 ^ b - 1
      decide (252706303 ≤ p → p < 253755392 → p = 253755391)) = true := by
  fin_cases a <;> decide +kernel

private theorem zleaf_ge {p : ℕ} (hLo : 252706303 ≤ p) (hne : p ≠ 253755391)
    (hform : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q = 11) : 253755392 ≤ p := by
  by_contra! hHi
  obtain ⟨a, b, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero p) hform
  change p + 1 = 2 ^ a * 11 ^ b at hform
  have ha : a < 28 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hle : 2 ^ a ≤ p + 1 := by
      rw [hform]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 28 ≤ 253755392)
      (hpow.trans (hle.trans (Nat.succ_le_of_lt hHi)))
  have hb : b < 9 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    have hle : 11 ^ b ≤ p + 1 := by
      rw [hform]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    exact (by decide : ¬ 11 ^ 9 ≤ 253755392)
      (hpow.trans (hle.trans (Nat.succ_le_of_lt hHi)))
  have hrow := List.all_eq_true.mp (checked_shapes ⟨a, ha⟩) b (List.mem_range.mpr hb)
  have heq : 2 ^ a * 11 ^ b - 1 = p := by rw [← hform, Nat.add_sub_cancel]
  dsimp only at hrow
  rw [heq] at hrow
  exact hne ((of_decide_eq_true hrow) hLo hHi)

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
    OMA.Erdos1052Z11MersenneTailAfterThirtyOne.tailBound) * zBudget T β

private theorem weighted_leaf_product {L : Finset ℕ}
    (hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ L, 11 ∣ p + 1 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q = 11)
    (hβ : ∀ p ∈ L, 1 ≤ leafWeight p ∧ leafWeight p ≤ B p)
    (hOutside : ∀ p ∈ L, p ∉ coreWith103 → 252706303 ≤ p) :
    (∏ p ∈ L, leafWeight p) ≤ zBudget weightedTailBound leafWeight := by
  let L' := L.erase 253755391
  have hSub : L' ⊆ L := Finset.erase_subset _ _
  have hBase := checked_leaves leafWeight L'
    (fun p hp => hLp p (hSub hp)) (fun p hp => hform p (hSub hp))
    (fun p hp => hβ p (hSub hp))
    (fun p hp hout => zleaf_ge (hOutside p (hSub hp) hout) (Finset.ne_of_mem_erase hp)
      (hform p (hSub hp)).2)
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
  have hProdPos : 0 ≤ ∏ p ∈ L', leafWeight p :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (hβ p (hSub hp)).1
  have hWeighted : (∏ p ∈ L, leafWeight p) ≤ weight253 * zBudget tailBound leafWeight := by
    by_cases hMem : 253755391 ∈ L
    · rw [← Finset.mul_prod_erase _ _ hMem]
      exact mul_le_mul (by decide +kernel : leafWeight 253755391 ≤ weight253)
        hBase hProdPos (by decide +kernel)
    · have hEq : L' = L := Finset.erase_eq_of_notMem hMem
      rw [hEq] at hBase hProdPos
      exact hBase.trans (by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right (by decide +kernel : 1 ≤ weight253) (hProdPos.trans hBase)))
  convert hWeighted using 1
  simp only [weightedTailBound, zBudget]
  ring

/-- The least simple prime outside the core cannot be 252706303.
The argument permits both 253755391 and the near source of 1933. -/
theorem impossible_of_252706303_minimum {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h252 : 252706303 ∈ P) (hFar : ∀ p ∈ P, p ∉ coreWith103 → 252706303 ≤ p)
    (hSource1933 : ∀ p ∈ P, 1933 ∣ p + 1 → p = 348372991 ∨ 2100000000 ≤ p) : False := by
  have hCap : (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) *
      leafCap weightedTailBound < 2 := by decide +kernel
  have hZPos : 0 ≤ zBudget weightedTailBound leafWeight := by decide +kernel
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
    by_cases hc253755391 : c = 253755391
    · subst c
      exact far (by decide) (source253_ge hP E hm4 he4 hC hc hp hd) (by decide +kernel)
    by_cases hc252706303 : c = 252706303
    · subst c
      exact far (by decide) (source252_ge hP E hm4 he4 hC h252 hp hd) (by decide +kernel)
    by_cases hc348372991 : c = 348372991
    · subst c
      exact far (by decide) (assigned_source_ge (hP p hp).1 (hP p hp).2 hd hmin) (by decide +kernel)
    by_cases hc907039141 : c = 907039141
    · subst c
      exact far (by decide) (assigned_source907039141_ge (hP p hp).1 (hP p hp).2 hd hmin) (by decide +kernel)
    by_cases hc1289301463 : c = 1289301463
    · subst c
      exact far (by decide) (assigned_source1289301463_ge (hP p hp).1 (hP p hp).2 hd hmin) (by decide +kernel)
    by_cases hc959512447 : c = 959512447
    · subst c
      exact far (by decide) (assigned_source959512447_ge (hP p hp).1 (hP p hp).2 hd hmin) (by decide +kernel)
    by_cases hc453519571 : c = 453519571
    · subst c
      rcases assigned_source453519571_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · decide +kernel
      · exact far (by decide) hlo (by decide +kernel)
    by_cases hc1933 : c = 1933
    · subst c
      rcases hSource1933 p hp hd with rfl | hlo
      · decide +kernel
      · exact far (by decide) hlo (by decide +kernel)
    by_cases hc10307263 : c = 10307263
    · subst c
      rcases assigned_source10307263_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · decide +kernel
      · exact far (by decide) hlo (by decide +kernel)
    by_cases hc1331923 : c = 1331923
    · subst c
      rcases assigned_source1331923_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · decide +kernel
      · exact far (by decide) hlo (by decide +kernel)
    by_cases hc7496191 : c = 7496191
    · subst c
      rcases assigned_source7496191_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · decide +kernel
      · exact far (by decide) hlo (by decide +kernel)
    by_cases hc493567 : c = 493567
    · subst c
      have eq := F3 493567 (hP 493567 hc).1 (by decide) (by decide) p hp 252706303 h252 hd
        (by decide)
      rw [eq]
      decide +kernel
    have hExtra : c ∉ weightedExtras := by
      simp [weightedExtras, hc253755391, hc348372991, hc252706303, hc453519571, hc907039141,
        hc1289301463, hc959512447]
    have hcCore : c ∈ coreWith103 := by
      by_contra hout
      exact hne (by simp only [weight, if_neg hExtra, if_neg hout])
    have hc11 : c ∉ ({11} : Finset ℕ) := by
      intro hh
      exact h11 (Finset.mem_singleton.mp hh ▸ hc)
    have hSpecial : c ∉ specialCore := by
      simp [specialCore, hc1933, hc493567, hc10307263, hc1331923, hc7496191]
    rcases checked_weights.2 c hcCore hSpecial with
      rfl | rfl | ⟨hremain, hcap⟩ | ⟨hs, hsd, hcap⟩
    · exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    · have hFloor : ∀ c ∈ farSources, 2 ≤ farFloor c := by decide
      exact far (hFloor c hremain) (farFloor_ge hP hFar hp hremain hd hmin) hcap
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
  have hM := OMA.Erdos1052Z11MersenneTailAfterThirtyOne.leaf_product leafWeight (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have eq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (eq ▸ hqd)))
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => leafWeight_one (p := p) hp)
    (by decide +kernel)
  have hZ := weighted_leaf_product (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => hFar p (hLP (Finset.mem_filter.mp hp).1))
  have hsplit : ∏ p ∈ L, leafWeight p =
      (∏ p ∈ M, leafWeight p) * ∏ p ∈ Z, leafWeight p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) leafWeight
  have hconvert : ∏ p ∈ L, weight p = ∏ p ∈ L, leafWeight p :=
    Finset.prod_congr rfl (fun p hp => (hLeafEq p hp).symm)
  have htot : ∏ p ∈ L, weight p ≤ leafCap weightedTailBound := by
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

end OMA.Erdos1052Z11Exclude252706303Minimum
