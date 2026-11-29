import Erdos1052H2Z53Complete8191Extended152Sources
import Erdos1052H2Z53Complete8191RequiresSmallExtra
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)

open private ratio leafExceptions shifted_fiber_bound split_product from Erdos1052H2Z53Without6781
open private small_mersenne_values from Erdos1052H2Z23BothExtensions
open private chainLeafTail chain_leaf_cap_for_weight from Erdos1052H2Z53Complete8191RequiresSmallExtra

/-- Five possible next simple divisors in the branch with extra 152450047. -/
def nextCandidatesAfter152450047 : Finset ℕ :=
  {1462302223, 1778058367, 2147477503, 2147483647, 2944909171}

private theorem composite_mersenne_32_to_40 {k : ℕ}
    (hlo : 32 ≤ k) (hhi : k ≤ 40) : ¬ (2 ^ k - 1).Prime := by
  intro hp
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 31) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 223) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp

private theorem mersenne_product_without_2147483647 (β : ℕ → ℚ) {T : Finset ℕ}
    (hTp : ∀ p ∈ T, p.Prime) (hn : 2147483647 ∉ T)
    (hM : ∀ p ∈ T, ∃ k, p + 1 = 2 ^ k)
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ratio p)
    (hD : ∀ p ∈ mersenneExceptions, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ mersenneExceptions, β p) * (549755813888 / 549755813887) := by
  have hM' : ∀ p ∈ T.filter (fun p => p ∉ mersenneExceptions), ∃ k, 40 < k ∧ p + 1 = 2 ^ k * 1 := by
    intro p hp
    obtain ⟨hpT, hpD⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := hM p hpT
    refine ⟨k, ?_, by simpa using hk⟩
    by_contra! hhi
    have hEq : 2 ^ k - 1 = p := by omega
    by_cases h30 : k ≤ 30
    · exact hpD (hEq ▸ small_mersenne_values h30 (hEq.symm ▸ hTp p hpT))
    have hn31 : k ≠ 31 := by
      intro hn31
      subst k
      exact hn ((show 2147483647 = p from hEq) ▸ hpT)
    exact composite_mersenne_32_to_40 (by omega) hhi (hEq.symm ▸ hTp p hpT)
  have hrest := shifted_fiber_bound (s := 40) (u := 1) (by decide) hM'
  norm_num at hrest
  exact (split_product β hβ hD).trans (mul_le_mul_of_nonneg_left hrest
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))

private def unitaryFactor (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def farWeight (p bound : ℕ) : ℚ := unitaryFactor p * ratio bound

private def source13891081Weight : ℚ := farWeight 13891081 455182942207

private def source6945541Weight : ℚ := unitaryFactor 6945541 * source13891081Weight

private def source3472771Weight : ℚ := unitaryFactor 3472771 * source6945541Weight

private def source16381Weight : ℚ := unitaryFactor 16381 * source3472771Weight

private def source1048573Weight : ℚ := farWeight 1048573 20000000000

private def source1724413Weight : ℚ := farWeight 1724413 56505565183

private def source862207Weight : ℚ := unitaryFactor 862207 * source1724413Weight

private def source421Weight : ℚ := unitaryFactor 421 * source862207Weight

private def withoutNextWeight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else
  if p = 5 then unitaryFactor p else
  if p = 7 then unitaryFactor 7 * unitaryFactor 13 else
  if p = 13 then unitaryFactor p else
  if p = 31 then 1 else
  if p = 127 then unitaryFactor 127 * farWeight 430783 20000000000 else
  if p = 211 then unitaryFactor 211 * source421Weight else
  if p = 421 then source421Weight else
  if p = 3391 then unitaryFactor 3391 * farWeight 1736191 20000000000 else
  if p = 8191 then unitaryFactor 8191 * source16381Weight else
  if p = 13567 then farWeight p 20000000000 else
  if p = 16381 then source16381Weight else
  if p = 131071 then 1 else
  if p = 430783 then farWeight p 20000000000 else
  if p = 524287 then unitaryFactor 524287 * source1048573Weight else
  if p = 862207 then source862207Weight else
  if p = 1048573 then source1048573Weight else
  if p = 1438207 then farWeight p 47127166975 else
  if p = 1724413 then source1724413Weight else
  if p = 1736191 then farWeight p 20000000000 else
  if p = 3472771 then source3472771Weight else
  if p = 6945541 then source6945541Weight else
  if p = 13891081 then source13891081Weight else
  if p = 92045311 then 1 else
  if p = 152450047 then farWeight p 4995483140095 else
  if p = 252495391 then 1 else
  ratio p

private theorem withoutNextWeight_bounds {p : ℕ}
    (hp : 2 ≤ p) (hn : p ∉ ({31, 131071, 92045311, 252495391} : Finset ℕ)) :
    1 + 1 / (p : ℚ) ≤ withoutNextWeight p ∧ withoutNextWeight p ≤ ratio p := by
  by_cases h3 : p = 3
  · subst p; decide +kernel
  by_cases h5 : p = 5
  · subst p; decide +kernel
  by_cases h7 : p = 7
  · subst p; decide +kernel
  by_cases h13 : p = 13
  · subst p; decide +kernel
  by_cases h31 : p = 31
  · subst p; exact (hn (by decide)).elim
  by_cases h127 : p = 127
  · subst p; decide +kernel
  by_cases h211 : p = 211
  · subst p; decide +kernel
  by_cases h421 : p = 421
  · subst p; decide +kernel
  by_cases h3391 : p = 3391
  · subst p; decide +kernel
  by_cases h8191 : p = 8191
  · subst p; decide +kernel
  by_cases h13567 : p = 13567
  · subst p; decide +kernel
  by_cases h16381 : p = 16381
  · subst p; decide +kernel
  by_cases h131071 : p = 131071
  · subst p; exact (hn (by decide)).elim
  by_cases h430783 : p = 430783
  · subst p; decide +kernel
  by_cases h524287 : p = 524287
  · subst p; decide +kernel
  by_cases h862207 : p = 862207
  · subst p; decide +kernel
  by_cases h1048573 : p = 1048573
  · subst p; decide +kernel
  by_cases h1438207 : p = 1438207
  · subst p; decide +kernel
  by_cases h1724413 : p = 1724413
  · subst p; decide +kernel
  by_cases h1736191 : p = 1736191
  · subst p; decide +kernel
  by_cases h3472771 : p = 3472771
  · subst p; decide +kernel
  by_cases h6945541 : p = 6945541
  · subst p; decide +kernel
  by_cases h13891081 : p = 13891081
  · subst p; decide +kernel
  by_cases h92045311 : p = 92045311
  · subst p; exact (hn (by decide)).elim
  by_cases h152450047 : p = 152450047
  · subst p; decide +kernel
  by_cases h252495391 : p = 252495391
  · subst p; exact (hn (by decide)).elim
  simp only [withoutNextWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127,
    if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567, if_neg h16381, if_neg h131071,
    if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1048573, if_neg h1438207, if_neg h1724413,
    if_neg h1736191, if_neg h3472771, if_neg h6945541, if_neg h13891081, if_neg h92045311,
    if_neg h152450047, if_neg h252495391]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem without_next_mersenne_weights :
    ∀ p ∈ mersenneExceptions, 1 ≤ withoutNextWeight p := by
  decide +kernel

private theorem without_next_leaf_weights :
    ∀ p ∈ refinedLeafExceptions, 1 ≤ withoutNextWeight p := by
  decide +kernel

private theorem without_next_products_lt_two :
    (1 + 1 / (2 : ℚ) ^ 42) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, withoutNextWeight p) * (549755813888 / 549755813887)) *
        ((∏ p ∈ refinedLeafExceptions, withoutNextWeight p) * chainLeafTail)) < 2 := by
  decide +kernel

set_option maxHeartbeats 4500000 in
/-- The exclusive 152450047 option in the complete 8191 branch requires
another simple divisor among five tested candidates. -/
theorem exists_next_source_of_complete_8191_with_152450047 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (h3div : 3 ∣ m / 2) (h20 : m % 20 ≠ 10)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h1048573P : 1048573 ∈ P) (h152450047P : 152450047 ∈ P) :
    ∃ p ∈ nextCandidatesAfter152450047, p ∈ P := by
  classical
  by_contra! hn
  have hCore := complete8191SourceChainCore_subset hP hzP E hm4 hm (by omega) h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
  obtain ⟨hcut, hn46019263, hn92045311⟩ :=
    additional_prime_ge_130634420_of_complete_8191_1048573 hP hzP E hm4 hm (by omega) h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
  have hm42 : 42 ≤ m := by
    obtain ⟨k,hk⟩ := h3div
    omega
  have hNoLow {q : ℕ} (h : q < 130634420) (hn : q ∉ complete8191SourceChainCore) : q ∉ P :=
    fun hp => (not_le_of_gt h) (hcut q hp hn)
  have hn31 := hNoLow (q := 31) (by decide) (by decide)
  have hn131071 := hNoLow (q := 131071) (by decide) (by decide)
  obtain ⟨_, hUnique, hFloor⟩ := small_extra_cases_of_complete_8191_1048573 hP hzP E hm4 hm (by omega)
    h3div h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
  have hn222232447 : 222232447 ∉ P := fun h => (by decide : 222232447 ≠ 152450047)
    (hUnique 222232447 h 152450047 h152450047P (by decide) (by decide))
  have hn252495391 : 252495391 ∉ P := fun h => (by decide : 252495391 ≠ 152450047)
    (hUnique 252495391 h 152450047 h152450047P (by decide) (by decide))
  have hn304899883 : 304899883 ∉ P := fun h => (by decide : ¬ 912887941 ≤ 304899883)
    (hFloor 152450047 h152450047P (by decide) 304899883 h (by decide))
  have hn1462302223 := hn 1462302223 (by decide)
  have hn1778058367 := hn 1778058367 (by decide)
  have hn2147477503 := hn 2147477503 (by decide)
  have hn2147483647 := hn 2147483647 (by decide)
  have hn2944909171 := hn 2944909171 (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ withoutNextWeight p ∧ withoutNextWeight p ≤ ratio p := by
    intro p hp
    refine withoutNextWeight_bounds (hP p hp).1.two_le ?_
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> contradiction
  have hSources {q p : ℕ} (hqT : q ∈ sourceClosureTargets) (hq : q ∈ P)
      (hp : p ∈ P) (hd : q ∣ p + 1) :
      p ∈ sourceClosureExceptions q ∨ q * sourceClosureThreshold q - 1 ≤ p :=
    supplier_cases_after_complete8191_source_chain hP E hm4 h3div hCore hcut hqT hq hp hd
  have hExtendedSources {q p : ℕ} (hqT : q ∈ testedAfter152450047) (hq : q ∈ P)
      (hp : p ∈ P) (hd : q ∣ p + 1) :
      p ∈ sourceExceptionsAfter152450047 q ∨ q * 32768 - 1 ≤ p :=
    source_cases_with_extended_cofactor_after_152450047 hP E hm4 h3div hCore hcut hqT hq hp hd
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      withoutNextWeight c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * withoutNextWeight p ≤ withoutNextWeight c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      decide +kernel
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h13 : c = 13
    · subst c
      exact (three_not_dvd_half_of_supplier_13 hP E hm4 hp hd h3div).elim
    by_cases h7 : c = 7
    · subst c
      have hEq := F3 7 (hP 7 hc).1 (by decide) (by decide) p hp 13
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h127 : c = 127
    · subst c
      have hEq := F3 127 (hP 127 hc).1 (by decide) (by decide) p hp 430783
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h211 : c = 211
    · subst c
      have hEq := F3 211 (hP 211 hc).1 (by decide) (by decide) p hp 421
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h421 : c = 421
    · subst c
      have hEq := F3 421 (hP 421 hc).1 (by decide) (by decide) p hp 862207
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h3391 : c = 3391
    · subst c
      have hEq := F3 3391 (hP 3391 hc).1 (by decide) (by decide) p hp 1736191
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h8191 : c = 8191
    · subst c
      have hEq := F3 8191 (hP 8191 hc).1 (by decide) (by decide) p hp 16381
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h16381 : c = 16381
    · subst c
      have hEq := F3 16381 (hP 16381 hc).1 (by decide) (by decide) p hp 3472771
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h524287 : c = 524287
    · subst c
      have hEq := F3 524287 (hP 524287 hc).1 (by decide) (by decide) p hp 1048573
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h862207 : c = 862207
    · subst c
      have hEq := F3 862207 (hP 862207 hc).1 (by decide) (by decide) p hp 1724413
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h3472771 : c = 3472771
    · subst c
      have hEq := F3 3472771 (hP 3472771 hc).1 (by decide) (by decide) p hp 6945541
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h6945541 : c = 6945541
    · subst c
      have hEq := F3 6945541 (hP 6945541 hc).1 (by decide) (by decide) p hp 13891081
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h13567 : c = 13567
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ ({46019263} : Finset ℕ) ∨ 20000010121 ≤ p at hs
      have hf := hs.resolve_left (fun h => hn46019263 (Finset.mem_singleton.mp h ▸ hp))
      exact far_step (c := 13567) (N := 20000000000) (by decide) ((by decide : 20000000000 ≤ 20000010121).trans hf) hwp (by decide +kernel)
    by_cases h430783 : c = 430783
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ (∅ : Finset ℕ) ∨ 20000393123 ≤ p at hs
      have hf := hs.resolve_left (Finset.notMem_empty _)
      exact far_step (c := 430783) (N := 20000000000) (by decide) ((by decide : 20000000000 ≤ 20000393123).trans hf) hwp (by decide +kernel)
    by_cases h1736191 : c = 1736191
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ ({222232447} : Finset ℕ) ∨ 20000920319 ≤ p at hs
      have hf := hs.resolve_left (fun h => hn222232447 (Finset.mem_singleton.mp h ▸ hp))
      exact far_step (c := 1736191) (N := 20000000000) (by decide) ((by decide : 20000000000 ≤ 20000920319).trans hf) hwp (by decide +kernel)
    by_cases h1048573 : c = 1048573
    · subst c
      have hs := hExtendedSources (by decide) hc hp hd
      change p ∈ ({2147477503, 28451979781} : Finset ℕ) ∨ 34359640063 ≤ p at hs
      have hf : 20000000000 ≤ p := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl | rfl) | hfar
        · exact (hn2147477503 hp).elim
        · decide
        · exact (by decide : 20000000000 ≤ 34359640063).trans hfar
      exact far_step (c := 1048573) (N := 20000000000) (by decide) hf hwp (by decide +kernel)
    by_cases h1438207 : c = 1438207
    · subst c
      have hs := hExtendedSources (by decide) hc hp hd
      change p ∈ ({304899883} : Finset ℕ) ∨ 47127166975 ≤ p at hs
      have hf := hs.resolve_left (fun h => hn304899883 (Finset.mem_singleton.mp h ▸ hp))
      exact far_step (c := 1438207) (N := 47127166975) (by decide) hf hwp (by decide +kernel)
    by_cases h1724413 : c = 1724413
    · subst c
      have hs := hExtendedSources (by decide) hc hp hd
      change p ∈ ({1462302223} : Finset ℕ) ∨ 56505565183 ≤ p at hs
      have hf := hs.resolve_left (fun h => hn1462302223 (Finset.mem_singleton.mp h ▸ hp))
      exact far_step (c := 1724413) (N := 56505565183) (by decide) hf hwp (by decide +kernel)
    by_cases h13891081 : c = 13891081
    · subst c
      have hs := hExtendedSources (by decide) hc hp hd
      change p ∈ ({1778058367, 2944909171} : Finset ℕ) ∨ 455182942207 ≤ p at hs
      have hf : 455182942207 ≤ p := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl | rfl) | hfar
        · exact (hn1778058367 hp).elim
        · exact (hn2944909171 hp).elim
        · exact hfar
      exact far_step (c := 13891081) (N := 455182942207) (by decide) hf hwp (by decide +kernel)
    by_cases h152450047 : c = 152450047
    · subst c
      have hs := hExtendedSources (by decide) hc hp hd
      change p ∈ (∅ : Finset ℕ) ∨ 4995483140095 ≤ p at hs
      have hf := hs.resolve_left (Finset.notMem_empty _)
      exact far_step (c := 152450047) (N := 4995483140095) (by decide) hf hwp (by decide +kernel)
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h131071 : c ≠ 131071 := fun h => hn131071 (h ▸ hc)
    have h92045311 : c ≠ 92045311 := fun h => hn92045311 (h ▸ hc)
    have h252495391 : c ≠ 252495391 := fun h => hn252495391 (h ▸ hc)
    exact (hne (by simp only [withoutNextWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13,
      if_neg h31, if_neg h127, if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567,
      if_neg h16381, if_neg h131071, if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1048573,
      if_neg h1438207, if_neg h1724413, if_neg h1736191, if_neg h3472771, if_neg h6945541,
      if_neg h13891081, if_neg h92045311, if_neg h152450047, if_neg h252495391])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (withoutNextWeight) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ withoutNextWeight x ∧ withoutNextWeight x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, withoutNextWeight p) * (549755813888 / 549755813887)
  let D := (∏ p ∈ refinedLeafExceptions, withoutNextWeight p) * chainLeafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), withoutNextWeight x ≤ C := by
    apply mersenne_product_without_2147483647 withoutNextWeight
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro hx
      exact hn2147483647 (hLP (Finset.mem_filter.mp hx).1)
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact without_next_mersenne_weights
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), withoutNextWeight x ≤ D := by
    apply chain_leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact without_next_leaf_weights
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (without_next_mersenne_weights p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (without_next_leaf_weights p hp))
    (by norm_num [chainLeafTail])
  have hX : ∏ x ∈ L, withoutNextWeight x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  apply table_close hm42 ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) without_next_products_lt_two
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))


end OMA.Erdos1052Z53With421.Branch8191
