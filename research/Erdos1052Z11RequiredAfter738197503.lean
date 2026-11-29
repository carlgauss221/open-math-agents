import Erdos1052Z11CloseFourth907039141
import Erdos1052Z11SieveAfter738197503
import Erdos1052Z11WideSourceCuts228223And493567
import Erdos1052Z11WideAssignedSourceCutsExterior
import Erdos1052Z11WeightedLeavesWith27437936767
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RequiredAfter738197503

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11AssignedSourcesAt119002003
open OMA.Erdos1052Z11DeepAssignedSourcesAt87093247
open OMA.Erdos1052Z11DeepAssignedSourcesAt77948683
open OMA.Erdos1052Z11WideAssignedSources10307263 (assigned_source1319329663_ge)
open OMA.Erdos1052Z11SourcesAfter10307263 (targets source_values unique_source_cases_of_balance)
open OMA.Erdos1052Z11SourceChainsAt252706303
open OMA.Erdos1052Z11WideAssignedSource493567 (assigned_source493567_cases)
open OMA.Erdos1052Z11WeightedLeavesWith27437936767 (weighted tailBound leaf_product)
open OMA.Erdos1052Z11WideAssignedSourceCutsExterior
  (assigned_source16240345087_cases assigned_source32480690173_ge assigned_source27437936767_ge
    assigned_source21076565773_ge)
open private weightedExtras from Erdos1052Z11RequiredPairAfter119002003
open private source252_ge from Erdos1052Z11Exclude252706303Minimum
open private source253_ge from Erdos1052Z11Required348372991At253755391
open private remainingSources fixedSupplier chain
  from Erdos1052Z11NextUpperAfter10307263
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open private extraWeightTwo refinedExtras specialCore omissions
  from Erdos1052Z11RequiredPairAfter907039141

open OMA.Erdos1052Z11SieveAfter738197503 (coreWith738)
open private combinedSourceWeight from Erdos1052Z11NextUpperAfter1289301463
open private abundance_bound_from_steps_with_weights leafCapForWeights from Erdos1052Z11RequiredPairAfter1714871047

def closeSources : Finset ℕ := {2618044087, 3429742051, 3429742093, 3832102867}

private def sourcePairs : List (Finset ℕ) :=
  [{2618044087, 3429742051}, {2618044087, 3429742093}, {2618044087, 3832102867},
    {3429742051, 3429742093}, {3429742051, 3832102867}, {3429742093, 3832102867}]

private def excludedPrimes (branch : Fin 25) : Finset ℕ :=
  match branch.val with
  | 0 => {907039141}
  | 1 => {959512447, 1289301463}
  | 2 => {959512447, 1714871047}
  | 3 => {959512447, 2147477503}
  | 4 => {959512447, 2147483647}
  | 5 => {1289301463, 1714871047}
  | 6 => {1289301463, 2147477503}
  | 7 => {1289301463, 2147483647}
  | 20 => {1714871047, 2147477503}
  | 21 => {1714871047, 2147483647}
  | 22 => {1714871047, 2618044087}
  | 23 => {1714871047, 3429742051}
  | 24 => {1714871047, 3429742093, 3832102867}
  | k + 8 =>
      if k < 6 then insert 959512447 (sourcePairs[k]?.getD ∅)
      else insert 1289301463 (sourcePairs[k - 6]?.getD ∅)

private def weight21076565773 : ℚ := W 21076565773 * B 3709475576047

private def exteriorWeight (branch : Fin 25) : ℕ → ℚ
  | 453519571 =>
      if 907039141 ∈ excludedPrimes branch then W 453519571 * B 232202020351
      else extraWeightTwo 453519571
  | 738197503 => W 738197503 * B 2078764168447
  | 2147483647 => W 2147483647 * B 519691042573
  | 16240345087 => W 16240345087 * (W 32480690173 * B 2128654511177727)
  | 32480690173 => W 32480690173 * B 2128654511177727
  | 27437936767 => W 27437936767 * B 146079575347507
  | 21076565773 => weight21076565773
  | 1714871047 =>
      if 3429742093 ∈ excludedPrimes branch then W 1714871047 * B 219503494015
      else extraWeightTwo 1714871047
  | 77948683 =>
      if 3429742051 ∈ excludedPrimes branch then W 77948683 * B 159638902783
      else extraWeightTwo 77948683
  | 87093247 =>
      if 3832102867 ∈ excludedPrimes branch then W 87093247 * weight21076565773
      else extraWeightTwo 87093247
  | p => extraWeightTwo p

private def sourceWeight (branch : Fin 25) : ℕ → ℚ
  | 228223 => B 104171475457
  | 493567 => B 42044011327
  | 10307263 => exteriorWeight branch 453519571
  | 7496191 =>
      if 959512447 ∈ excludedPrimes branch then B 7256312887 else extraWeightTwo 959512447
  | 1331923 =>
      if 1289301463 ∈ excludedPrimes branch then B 43644452863 else extraWeightTwo 1289301463
  | 1048573 =>
      if 2147477503 ∈ excludedPrimes branch then B 68719280127 else extraWeightTwo 2147477503
  | 2704591 =>
      if 2618044087 ∈ excludedPrimes branch then B 22156009471 else extraWeightTwo 2618044087
  | 1933 => exteriorWeight branch 87093247
  | c => combinedSourceWeight c

private def boundedPrimes : Finset ℕ :=
  insert 21076565773 (insert 16240345087 (insert 32480690173 (insert 27437936767 refinedExtras)))

private def weight (branch : Fin 25) (p : ℕ) : ℚ :=
  if p ∈ boundedPrimes then exteriorWeight branch p
  else if p ∈ coreWith103 then
    ((chain p).map W).prod *
      if (chain p).getLastD 0 ∈ remainingSources then sourceWeight branch ((chain p).getLastD 0) else 1
  else B p

private def CheckedWeights (branch : Fin 25) : Prop :=
  (∀ p ∈ coreWith103 ∪ boundedPrimes, W p ≤ weight branch p ∧ weight branch p ≤ B p) ∧
  (∀ c ∈ coreWith103, c ∉ specialCore →
    c = 5 ∨ c = 61 ∨
    (fixedSupplier c ∈ coreWith103 ∧ c ∣ fixedSupplier c + 1 ∧
      W c * weight branch (fixedSupplier c) ≤ weight branch c))

private theorem checked_weights (branch : Fin 25) : CheckedWeights branch := by
  unfold CheckedWeights
  fin_cases branch <;> decide +kernel

private theorem weight_bounds (branch : Fin 25) {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight branch p ∧ weight branch p ≤ B p := by
  by_cases ht : p ∈ boundedPrimes
  · exact (checked_weights branch).1 p (Finset.mem_union_right _ ht)
  · by_cases hcore : p ∈ coreWith103
    · exact (checked_weights branch).1 p (Finset.mem_union_left _ hcore)
    · rw [weight, if_neg ht, if_neg hcore]
      exact ⟨one_add_le_B hp, le_rfl⟩

private theorem far {branch : Fin 25} {p c N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight branch c) : W c * weight branch p ≤ weight branch c :=
  (mul_le_mul_of_nonneg_left ((weight_bounds branch (hN.trans hp)).2.trans (B_anti hN hp))
    (zero_le_one.trans (weight_one c))).trans hcap

private def leafOmissions : Finset ℕ := omissions.erase 738197503

private def leafWeight (branch : Fin 25) (p : ℕ) : ℚ :=
  if p ∈ leafOmissions ∪ excludedPrimes branch then 1 else weight branch p

private theorem leafWeight_one (branch : Fin 25) {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight branch p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds branch hp).1

/-- Each listed exclusion gives an abundance bound below two. -/
private theorem impossible_when_excluded {m e : ℕ} {P : Finset ℕ} (branch : Fin 25)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hExcluded : ∀ q ∈ excludedPrimes branch, q ∉ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith738 → 738197504 ≤ p) : False := by
  have hFixed : ∀ p ∈ coreWith738, p ∉ coreWith103 → 77948683 ≤ p := by decide
  have hLeast (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith103) : 77948683 ≤ p := by
    by_cases hcore : p ∈ coreWith738
    · exact hFixed p hcore hout
    · exact (by decide : 77948683 ≤ 738197504).trans (hFar p hp hcore)
  have hNo252 : 252706303 ∉ P := fun hp =>
    (by decide : ¬ 738197504 ≤ 252706303) (hFar 252706303 hp (by decide))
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
  have hTwo : 2 ^ 99 ∣ ∏ q ∈ coreWith103, (q + 1) := by fin_cases branch <;> decide +kernel
  have hEleven : 11 ^ 19 ∣ ∏ q ∈ coreWith103, (q + 1) := by fin_cases branch <;> decide +kernel
  obtain ⟨hm, he⟩ := valuation_lower_bounds_of_balance hP E h11
    (hTwo.trans hsubset) (hEleven.trans hsubset)
  have hBound (p : ℕ) (hp : p ∈ P) : W p ≤ weight branch p ∧ weight branch p ≤ B p :=
    weight_bounds branch (hP p hp).1.two_le
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight branch c ≠ B c → W c * weight branch p ≤ weight branch c := by
    intro p hp c hc hd hmin hne
    by_cases hc1714871047 : c = 1714871047
    · subst c
      rcases OMA.Erdos1052Z11WideAssignedSourcesAt907039141.assigned_source1714871047_cases
          (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · fin_cases branch <;> first | exact (hExcluded _ (by decide) hp).elim | decide +kernel
      · exact far (by decide) hlo (by fin_cases branch <;> decide +kernel)
    by_cases hc3429742093 : c = 3429742093
    · subst c
      exact far (by decide)
        (OMA.Erdos1052Z11WideAssignedSourcesAt907039141.assigned_source3429742093_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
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
        have hrExact : 3429742051 ∈ P := hsmall ▸ hr
        fin_cases branch <;> first | exact (hExcluded _ (by decide) hrExact).elim | decide +kernel
      · exact far (by decide) hlo (by fin_cases branch <;> decide +kernel)
    by_cases hc2618044087 : c = 2618044087
    · subst c
      exact far (by decide) (assigned_source2618044087_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc3429742051 : c = 3429742051
    · subst c
      exact far (by decide) (assigned_source3429742051_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc87093247 : c = 87093247
    · subst c
      obtain ⟨r, ⟨hr, hdr, hcase⟩, _⟩ :=
        unique_source_cases_of_balance hP E hm4 he4 hC h870 (by decide : 87093247 ∈ targets)
      obtain ⟨_, _, hSmall, hLarge, _, _⟩ := source_values
      rw [hSmall, hLarge] at hcase
      have heq := F3 87093247 (hP 87093247 h870).1 (by decide) (by decide) p hp r hr hd hdr
      rw [heq]
      rcases hcase with hsmall | hlo
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
        rcases hsmall with rfl | rfl
        · fin_cases branch <;> first | exact (hExcluded _ (by decide) hr).elim | decide +kernel
        · fin_cases branch <;> decide +kernel
      · exact far (by decide) hlo (by fin_cases branch <;> decide +kernel)
    by_cases hc3832102867 : c = 3832102867
    · subst c
      exact far (by decide) (assigned_source3832102867_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc1319329663 : c = 1319329663
    · subst c
      exact far (by decide) (assigned_source1319329663_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc907039141 : c = 907039141
    · subst c
      exact far (by decide) (assigned_source907039141_ge (hP p hp).1 (hP p hp).2 hd hmin) (by fin_cases branch <;> decide +kernel)
    by_cases hc1289301463 : c = 1289301463
    · subst c
      exact far (by decide) (assigned_source1289301463_ge (hP p hp).1 (hP p hp).2 hd hmin) (by fin_cases branch <;> decide +kernel)
    by_cases hc959512447 : c = 959512447
    · subst c
      exact far (by decide) (assigned_source959512447_ge (hP p hp).1 (hP p hp).2 hd hmin) (by fin_cases branch <;> decide +kernel)
    by_cases hc453519571 : c = 453519571
    · subst c
      rcases assigned_source453519571_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · fin_cases branch <;> first | exact (hExcluded _ (by decide) hp).elim | decide +kernel
      · exact far (by decide) hlo (by fin_cases branch <;> decide +kernel)
    by_cases hc1933 : c = 1933
    · subst c
      have eq := F3 1933 (hP 1933 hc).1 (by decide) (by decide) p hp 87093247 h870 hd
        (by decide)
      rw [eq]
      fin_cases branch <;> decide +kernel
    by_cases hc10307263 : c = 10307263
    · subst c
      have eq := F3 10307263 (hP 10307263 hc).1 (by decide) (by decide) p hp
        453519571 h453 hd (by decide)
      rw [eq]
      fin_cases branch <;> decide +kernel
    by_cases hc1331923 : c = 1331923
    · subst c
      rcases OMA.Erdos1052Z11WideAssignedSource1331923.assigned_source1331923_cases
          (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · fin_cases branch <;> first | exact (hExcluded _ (by decide) hp).elim | decide +kernel
      · exact far (by decide) hlo (by fin_cases branch <;> decide +kernel)
    by_cases hc7496191 : c = 7496191
    · subst c
      rcases OMA.Erdos1052Z11WideAssignedSourcesAt907039141.assigned_source7496191_cases
          (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · fin_cases branch <;> first | exact (hExcluded _ (by decide) hp).elim | decide +kernel
      · exact far (by decide) hlo (by fin_cases branch <;> decide +kernel)
    by_cases hc2704591 : c = 2704591
    · subst c
      rcases assigned_source2704591_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | rfl | rfl | hlo
      · exact ((by decide : ¬ 738197504 ≤ 5409181) (hFar 5409181 hp (by decide))).elim
      · exact ((by decide : ¬ 738197504 ≤ 119002003)
          (hFar 119002003 hp (by decide))).elim
      · fin_cases branch <;> first | exact (hExcluded _ (by decide) hp).elim | decide +kernel
      · exact far (by decide) hlo (by fin_cases branch <;> decide +kernel)
    by_cases hc252706303 : c = 252706303
    · subst c
      exact far (by decide) (source252_ge hP E hm4 he4 hC hc hp hd)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc253755391 : c = 253755391
    · subst c
      exact far (by decide) (source253_ge hP E hm4 he4 hC hc hp hd)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc428717761 : c = 428717761
    · subst c
      exact far (by decide) (assigned_source428717761_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc738197503 : c = 738197503
    · subst c
      exact far (by decide) (OMA.Erdos1052Z11WideAssignedSourceCutsExterior.assigned_source738197503_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc2147477503 : c = 2147477503
    · subst c
      exact far (by decide)
        (OMA.Erdos1052Z11WideAssignedSourcesAt907039141.assigned_source2147477503_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc2147483647 : c = 2147483647
    · subst c
      exact far (by decide) (OMA.Erdos1052Z11WideAssignedSourceCutsExterior.assigned_source2147483647_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc228223 : c = 228223
    · subst c
      rcases OMA.Erdos1052Z11WideSourceCuts228223And493567.assigned_source228223_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · exact ((by decide : ¬ 77948683 ≤ 29212543) (hLeast 29212543 hp (by decide))).elim
      · exact far (by decide) hlo (by fin_cases branch <;> decide +kernel)
    by_cases hc1048573 : c = 1048573
    · subst c
      rcases assigned_source1048573_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | rfl | hlo
      · exact ((by decide : ¬ 77948683 ≤ 46137211) (hLeast 46137211 hp (by decide))).elim
      · fin_cases branch <;> first | exact (hExcluded _ (by decide) hp).elim | decide +kernel
      · exact far (by decide) hlo (by fin_cases branch <;> decide +kernel)
    by_cases hc493567 : c = 493567
    · subst c
      rcases OMA.Erdos1052Z11WideSourceCuts228223And493567.assigned_source493567_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · exact (hNo252 hp).elim
      · exact far (by decide) hlo (by fin_cases branch <;> decide +kernel)
    by_cases hc16240345087 : c = 16240345087
    · subst c
      rcases assigned_source16240345087_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · fin_cases branch <;> decide +kernel
      · exact far (by decide) hlo (by fin_cases branch <;> decide +kernel)
    by_cases hc32480690173 : c = 32480690173
    · subst c
      exact far (by decide) (assigned_source32480690173_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc27437936767 : c = 27437936767
    · subst c
      exact far (by decide) (assigned_source27437936767_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
    by_cases hc21076565773 : c = 21076565773
    · subst c
      exact far (by decide) (assigned_source21076565773_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases branch <;> decide +kernel)
    have hExtra : c ∉ boundedPrimes := by
      simp [boundedPrimes, refinedExtras, weightedExtras, hc16240345087, hc32480690173, hc27437936767, hc21076565773, hc1714871047, hc3429742093, hc77948683, hc2618044087, hc3429742051, hc87093247, hc3832102867, hc1319329663,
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
    rcases (checked_weights branch).2 c hcCore hSpecial with
      rfl | rfl | ⟨hs, hsd, hcap⟩
    · exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    · have eq := F3 c (hP c hc).1 (hP c hc).2 hc11 p hp (fixedSupplier c) (hC hs) hd hsd
      exact eq.symm ▸ hcap
  have hOmit : ∀ p ∈ leafOmissions, p < 738197504 ∧ p ∉ coreWith738 := by decide
  have hNotSmall (p : ℕ) (hp : p ∈ P) : p ∉ leafOmissions := by
    intro h
    obtain ⟨hlt, hout⟩ := hOmit p h
    exact (not_le_of_gt hlt) (hFar p hp hout)
  have hLower := abundance_bound_from_steps_with_weights hP E hm he (weight branch)
    (leafWeight branch) hBound hStep
    (fun p hp => by
      have hNo : p ∉ leafOmissions ∪ excludedPrimes branch := by
        intro h
        exact (Finset.mem_union.mp h).elim (hNotSmall p hp) (fun he => hExcluded p he hp)
      simp only [leafWeight, if_neg hNo])
    (fun _ hp => leafWeight_one branch hp) weighted (by decide) tailBound (by decide +kernel) (@leaf_product)
  have hCap : (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) *
      leafCapForWeights weighted (leafWeight branch) tailBound < (1999999999998 : ℚ) / 1000000000000 := by
    fin_cases branch <;> decide +kernel
  exact (not_lt_of_ge hLower) (hCap.trans (by norm_num))

theorem impossible_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hNo907 : 907039141 ∉ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith738 → 738197504 ≤ p) : False :=
  impossible_when_excluded 0 hP E hm4 he4 hC h779 h870 h453
    (fun _q hq hp => hNo907 ((Finset.mem_singleton.mp hq) ▸ hp)) hFar

def nextIfOneAbsent : Finset ℕ := {1714871047, 2147477503, 2147483647}

/-- The sixth prime comes from the indicated pair, and the absence of either member forces three further divisors. -/
theorem sixth_and_required_primes_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith738 → 738197504 ≤ p) :
    (959512447 ∈ P ∨ 1289301463 ∈ P) ∧
      ((959512447 ∉ P ∨ 1289301463 ∉ P) →
        ∀ p ∈ nextIfOneAbsent, p ∈ P) := by
  constructor
  · by_contra! h
    have hCases : ∀ q ∈ excludedPrimes (1 : Fin 25), q = 959512447 ∨ q = 1289301463 := by decide
    exact impossible_when_excluded 1 hP E hm4 he4 hC h779 h870 h453
      (fun q hq => (hCases q hq).elim (fun eq => eq.symm ▸ h.1) (fun eq => eq.symm ▸ h.2)) hFar
  · intro hEither p hp
    have hCases : ∀ c ∈ ({959512447, 1289301463} : Finset ℕ), ∀ p ∈ nextIfOneAbsent,
        ∃ branch : Fin 25, ∀ q ∈ excludedPrimes branch, q = c ∨ q = p := by decide +kernel
    have hForce (c : ℕ) (hc : c ∈ ({959512447, 1289301463} : Finset ℕ)) (hNo : c ∉ P) : p ∈ P := by
      by_contra hpNo
      obtain ⟨branch, hb⟩ := hCases c hc p hp
      exact impossible_when_excluded branch hP E hm4 he4 hC h779 h870 h453
        (fun q hq => (hb q hq).elim (fun eq => eq.symm ▸ hNo) (fun eq => eq.symm ▸ hpNo)) hFar
    exact hEither.elim (hForce 959512447 (by decide)) (hForce 1289301463 (by decide))

/-- With either sixth candidate absent, at least three of the four listed sources occur. -/
theorem at_least_three_close_sources_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith738 → 738197504 ≤ p) 
    (hEither : 959512447 ∉ P ∨ 1289301463 ∉ P) : 3 ≤ (closeSources ∩ P).card := by
  classical
  by_contra! hfew
  have hCard := Finset.card_sdiff_add_card_inter closeSources P
  have hFour : closeSources.card = 4 := by decide
  have hTwo : 1 < (closeSources \ P).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hTwo
  obtain ⟨haIn, haOut⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbIn, hbOut⟩ := Finset.mem_sdiff.mp hb
  have hCases : ∀ a ∈ closeSources, ∀ b ∈ closeSources, a ≠ b →
      ∀ d ∈ ({959512447, 1289301463} : Finset ℕ),
        ∃ branch : Fin 25, excludedPrimes branch ⊆ {a, b, d} := by decide +kernel
  have hForce (d : ℕ) (hd : d ∈ ({959512447, 1289301463} : Finset ℕ)) (hNot : d ∉ P) : False := by
    obtain ⟨branch, hSub⟩ := hCases a haIn b hbIn hab d hd
    apply impossible_when_excluded branch hP E hm4 he4 hC h779 h870 h453 _ hFar
    intro q hq
    have hPoss : q = a ∨ q = b ∨ q = d := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hSub hq
    rcases hPoss with rfl | rfl | rfl
    · exact haOut
    · exact hbOut
    · exact hNot
  exact hEither.elim (hForce 959512447 (by decide)) (hForce 1289301463 (by decide))

/-- The narrower pair requirement also follows from the contradiction. -/
theorem required_pair_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hNo907 : 907039141 ∉ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith738 → 738197504 ≤ p) :
    959512447 ∈ P ∧ 1289301463 ∈ P :=
  (impossible_of_balance hP E hm4 he4 hC h779 h870 h453 hNo907 hFar).elim

def nextWithout1714871047 : Finset ℕ := {2147477503, 2147483647, 2618044087, 3429742051}

/-- If 1714871047 is absent after the fourth divisor, its four alternatives are all required. -/
theorem required_if_1714871047_absent_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith738 → 738197504 ≤ p)
    (hNo : 1714871047 ∉ P) : nextWithout1714871047 ⊆ P := by
  intro p hp
  by_contra hpNo
  have hCases : ∀ p ∈ nextWithout1714871047,
      ∃ branch : Fin 25, ∀ q ∈ excludedPrimes branch, q = 1714871047 ∨ q = p := by decide +kernel
  obtain ⟨branch, hb⟩ := hCases p hp
  exact impossible_when_excluded branch hP E hm4 he4 hC h779 h870 h453
    (fun q hq => (hb q hq).elim (fun eq => eq.symm ▸ hNo) (fun eq => eq.symm ▸ hpNo)) hFar

/-- The simple source 3832102867 is required when 1714871047 is absent. -/
theorem required3832102867_if_1714871047_absent_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith738 → 738197504 ≤ p)
    (hNo : 1714871047 ∉ P)
    (hNo3429 : 3429742093 ∉ P) : 3832102867 ∈ P := by
  by_contra hNo3832
  apply impossible_when_excluded 24 hP E hm4 he4 hC h779 h870 h453 _ hFar
  intro q hq
  have hCases : ∀ q ∈ excludedPrimes (24 : Fin 25),
      q = 1714871047 ∨ q = 3429742093 ∨ q = 3832102867 := by decide
  rcases hCases q hq with rfl | rfl | rfl
  · exact hNo
  · exact hNo3429
  · exact hNo3832

end OMA.Erdos1052Z11RequiredAfter738197503
