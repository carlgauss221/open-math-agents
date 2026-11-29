import Erdos1052Z11Source466567
import Erdos1052Z11AllSmallThreePresentExtended
import Erdos1052Z11Source524287
import Erdos1052Z11Source1048573
import Erdos1052Z11FineLeavesExtended
import Erdos1052Z11SmallSourceCutoffs
import Erdos1052Z11Source468421
import Erdos1052Z11Required234211
import Erdos1052Z11ExcludeOnly524287
import Erdos1052Z11Source117127With862117
import Erdos1052Z11ForceAt862117
import Erdos1052Z11Force58321With862117
import Erdos1052Z11Source58321
import Erdos1052Z11Shared5503Source
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Required466567And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen kernel_balance_one one_add_le_B B_anti fiber_bound two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11At166237Bounds (three_assigned_source_bounds)
open OMA.Erdos1052Z11FineLeavesExtended (fineRemainder)
open OMA.Erdos1052Z11Shared5503Source (assigned_source5503_ge)
open OMA.Erdos1052Z11UniqueSource862117 (lower_bound)
open private prime862117 two_dvd_succ from Erdos1052Z11UniqueSource862117
open OMA.Erdos1052Z11Source58321 (source_cases_of_balance)
open OMA.Erdos1052Z11Force58321With862117 (forced_58321)
open private W B assigned131071_ge from Erdos1052Z11Force58321With862117

open OMA.Erdos1052Z11AllSmallThreePresent (core)
open OMA.Erdos1052Z11AllSmallThreePresentExtended (candidates additional_below_1724233_of_balance)
open OMA.Erdos1052Z11ForceAt862117 (forced_862117)
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private def weight (keep524 : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * (W 862117 * B 27587743))
  else if p = 223 then W 223 * (W 862117 * B 27587743)
  else if p = 862117 then W 862117 * B 27587743
  else if p = 43 then W 43 * (W 5503 * B 3874111)
  else if p = 5503 then W 5503 * B 3874111
  else if p = 127 then W 127 * (W 676147 * (W 1352293 * B 10818343))
  else if p = 241 then W 241 * (W 58321 *
    (if keep524 then B 29860351 else W 466567 * B 20528947))
  else if p = 58321 then W 58321 *
    (if keep524 then B 29860351 else W 466567 * B 20528947)
  else if p = 967 then W 967 * W 1933
  else if p = 1933 then W 1933
  else if p = 8191 then W 8191 * (W 16381 * B 720763)
  else if p = 16381 then W 16381 * B 720763
  else if p = 5323 then W 5323 * (W 234211 * (W 468421 * B 20610523))
  else if p = 234211 then W 234211 * (W 468421 * B 20610523)
  else if p = 117127 then W p * B 82457407
  else if p = 468421 then W p * B 20610523
  else if p = 466567 then W p * B 20528947
  else if p = 524287 then (if keep524 then W p * (W 1048573 * B 46137211) else 1)
  else if p = 1048573 then W p * B 46137211
  else if p = 676147 then W p * (W 1352293 * B 10818343)
  else if p = 1352293 then W p * B 10818343
  else if p = 131071 then W 131071 * B 4194271
  else B p

private theorem weight_bounds (keep524 : Bool) {p : ℕ} (hp : 2 ≤ p)
    (hkeep : p = 524287 → keep524 = true) : W p ≤ weight keep524 p ∧ weight keep524 p ≤ B p := by
  by_cases heq3 : p = 3
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq5 : p = 5
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq31 : p = 31
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq61 : p = 61
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq7 : p = 7
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq223 : p = 223
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq862117 : p = 862117
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq43 : p = 43
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq5503 : p = 5503
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq127 : p = 127
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq241 : p = 241
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq967 : p = 967
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq1933 : p = 1933
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq8191 : p = 8191
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq16381 : p = 16381
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq5323 : p = 5323
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq58321 : p = 58321
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq131071 : p = 131071
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq117127 : p = 117127
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq234211 : p = 234211
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq468421 : p = 468421
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq524287 : p = 524287
  · subst p
    rw [hkeep rfl]
    decide +kernel
  by_cases heq1048573 : p = 1048573
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq676147 : p = 676147
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq1352293 : p = 1352293
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq466567 : p = 466567
  · subst p
    cases keep524 <;> decide +kernel
  rw [show weight keep524 p = B p by simp only [weight, heq3, heq5, heq31, heq61, heq7, heq223, heq862117, heq43, heq5503, heq127, heq241, heq58321, heq967, heq1933, heq8191, heq16381, heq5323, heq131071, heq117127, heq234211, heq468421, heq524287, heq1048573, heq676147, heq1352293, heq466567, if_false]]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem weight_one (keep524 : Bool) (p : ℕ) (hp : 2 ≤ p) : 1 ≤ weight keep524 p := by
  by_cases h524 : p = 524287
  · subst p
    cases keep524 <;> decide +kernel
  · exact (show (1 : ℚ) ≤ W p by unfold W; exact le_add_of_nonneg_right (by positivity)).trans
      (weight_bounds keep524 hp (fun h => (h524 h).elim)).1

private theorem weight_le_B (keep524 : Bool) {p : ℕ} (hp : 2 ≤ p) : weight keep524 p ≤ B p := by
  by_cases h524 : p = 524287
  · subst p
    cases keep524 <;> decide +kernel
  · exact (weight_bounds keep524 hp (fun h => (h524 h).elim)).2

private theorem far {keep524 : Bool} {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight keep524 c) : W c * weight keep524 p ≤ weight keep524 c :=
  (mul_le_mul_of_nonneg_left ((weight_le_B keep524 (hN.trans hp)).trans (B_anti hN hp))
    (by unfold W; positivity)).trans hcap

/-- The first possible simple source after 468421 is at least 1873687. -/
theorem source234211_cutoff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 234211 ∣ p + 1) : p = 468421 ∨ 1873687 ≤ p := by
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 234211)
    (two_dvd_succ (hp.odd_of_ne_two hp2)) hd
  change p + 1 = 468422 * k at hk
  by_cases hlo : 1873687 ≤ p
  · exact Or.inr hlo
  · have hklo : 1 ≤ k := by omega
    have hkhi : k ≤ 3 := by omega
    interval_cases k
    · exact Or.inl (by omega)
    · have he : p = 936843 := by omega
      subst p
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 936843) (by decide) (by decide) hp).elim
    · have he : p = 1405265 := by omega
      subst p
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1405265) (by decide) (by decide) hp).elim

private theorem exclude_missing_one (keep524 : Bool) {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he4 : e % 4 = 2) (h13 : 13 ∉ P)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h862117 : 862117 ∈ P)
    (h5503 : 5503 ∈ P) (h16381 : 16381 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h58321 : 58321 ∈ P) (hC : core ⊆ P)
    (hmiss : if keep524 then 466567 ∉ P else 524287 ∉ P) : False := by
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
  obtain ⟨p0, hsrc, _⟩ := source_cases_of_balance hP hm4 he4 E h223 h1933 h5503 h862117 h58321
  have hp127Out {p : ℕ} (hd : 127 ∣ p + 1) : p ∉ core := by
    intro h
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
  have hp127Cases {p : ℕ} (hp : p ∈ P) (hd : 127 ∣ p + 1) :
      p = 676147 ∨ 1397761 ≤ p := by
    by_cases hlo : 1397761 ≤ p
    · exact Or.inr hlo
    · have hlist := additional_below_1724233_of_balance hP E hm4 he4 hC hp
        (hp127Out hd) (by omega)
      simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hlist
      rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((by decide : ¬ 127 ∣ 466567 + 1) hd).elim
      · exact ((by decide : ¬ 127 ∣ 468421 + 1) hd).elim
      · exact ((by decide : ¬ 127 ∣ 524287 + 1) hd).elim
      · exact Or.inl rfl
      · exact ((by decide : ¬ 127 ∣ 720763 + 1) hd).elim
      · exact ((by decide : ¬ 127 ∣ 1048573 + 1) hd).elim
      · exact ((by decide : ¬ 127 ∣ 1352293 + 1) hd).elim
      · exact Or.inr le_rfl
  have step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight keep524 c ≠ B c → W c * weight keep524 p ≤ weight keep524 c := by
    intro p hp c hcP hd hmin hne
    have mins (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
        c ≤ q := hmin q hq hq2 (by simpa using hq11) hqd
    by_cases heq3 : c = 3
    · subst c
      have eq := F3 3 (by decide) (by decide) (by decide) p hp 5 h5P hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq5 : c = 5
    · subst c
      exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    by_cases heq31 : c = 31
    · subst c
      have eq := F3 31 (by decide) (by decide) (by decide) p hp 61 h61P hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq61 : c = 61
    · subst c
      exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    by_cases heq7 : c = 7
    · subst c
      have eq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq223 : c = 223
    · subst c
      have eq := F3 223 (by decide) (by decide) (by decide) p hp 862117 h862117 hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq862117 : c = 862117
    · subst c
      exact far (N := 27587743) (by decide) (lower_bound (hP p hp).1 (hP p hp).2 hd) (by cases keep524 <;> decide +kernel)
    by_cases heq43 : c = 43
    · subst c
      have eq := F3 43 (by decide) (by decide) (by decide) p hp 5503 h5503 hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq5503 : c = 5503
    · subst c
      exact far (N := 3874111) (by decide)
        (assigned_source5503_ge hP hm4 he4 h223 h5503 h862117 E hp hd mins) (by cases keep524 <;> decide +kernel)
    by_cases heq127 : c = 127
    · subst c
      rcases hp127Cases hp hd with rfl | hlo
      · cases keep524 <;> decide +kernel
      · exact far (N := 1397761) (by decide) hlo (by cases keep524 <;> decide +kernel)
    by_cases heq241 : c = 241
    · subst c
      have eq := F3 241 (by decide) (by decide) (by decide) p hp 58321 h58321 hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq58321 : c = 58321
    · subst c
      have eq := F3 58321 (by norm_num) (by decide) (by decide) p hp p0 hsrc.1 hd hsrc.2.1
      subst p
      rcases hsrc.2.2 with rfl | rfl | hlo
      · cases keep524
        · decide +kernel
        · exact (hmiss hsrc.1).elim
      · cases keep524 <;> exact far (N := 29860351) (by decide) le_rfl (by decide +kernel)
      · have hlo' := (by decide : 29860351 ≤ 207972685).trans hlo
        cases keep524 <;> exact far (N := 29860351) (by decide) hlo' (by decide +kernel)
    by_cases heq967 : c = 967
    · subst c
      have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq1933 : c = 1933
    · subst c
      have eq := F3 1933 (by decide) (by decide) (by decide) p hp 862117 h862117 hd (by decide)
      subst p
      exact ((by decide : ¬ 1933 ≤ 223) (mins 223 (by decide) (by decide) (by decide) (by decide))).elim
    by_cases heq8191 : c = 8191
    · subst c
      have eq := F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381 hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq16381 : c = 16381
    · subst c
      exact far (N := 720763) (by decide)
        (three_assigned_source_bounds (hP p hp).1 (hP p hp).2 (Or.inr (Or.inl rfl)) hd mins)
        (by cases keep524 <;> decide +kernel)
    by_cases heq5323 : c = 5323
    · subst c
      have eq := F3 5323 (by norm_num) (by decide) (by decide) p hp 234211 (hC (by decide)) hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq234211 : c = 234211
    · subst c
      rcases source234211_cutoff (hP p hp).1 (hP p hp).2 hd with rfl | hlo
      · cases keep524 <;> decide +kernel
      · exact far (N := 1873687) (by decide) hlo (by cases keep524 <;> decide +kernel)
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
      exact far (N := 82457407) (by decide) (eq.symm ▸ rlo) (by cases keep524 <;> decide +kernel)
    by_cases heq131071 : c = 131071
    · subst c
      exact far (N := 4194271) (by decide)
        (assigned131071_ge (hP p hp).1 (hP p hp).2 hd mins) (by cases keep524 <;> decide +kernel)
    by_cases heq468421 : c = 468421
    · subst c
      have hs := OMA.Erdos1052Z11Source468421.source468421_cases_of_balance
        hP hm4 he4 E h223 h1933 h5503 h862117 h58321 hp hd
      have hlo : 20610523 ≤ p := by
        rcases hs with rfl | ⟨rfl, _, _⟩ | hl
        · exact le_rfl
        · decide
        · exact (by decide : 20610523 ≤ 1670389285).trans hl
      exact far (N := 20610523) (by decide) hlo (by cases keep524 <;> decide +kernel)
    by_cases heq524287 : c = 524287
    · subst c
      cases keep524
      · exact (hmiss hcP).elim
      · obtain ⟨r, hr, _⟩ := OMA.Erdos1052Z11Source524287.source_cases_of_balance
          hP hm4 he4 E h223 h1933 h5503 h862117 h58321 hcP
        have eq := F3 524287 (hP _ hcP).1 (by decide) (by decide) p hp r hr.1 hd hr.2.1
        subst p
        rcases hr.2.2 with rfl | rfl | rfl | hlo
        · decide +kernel
        · exact far (N := 16777183) (by decide) le_rfl (by decide +kernel)
        · exact far (N := 1476392191) (by decide) le_rfl (by decide +kernel)
        · exact far (N := 1869607441) (by decide) hlo (by decide +kernel)
    by_cases heq1048573 : c = 1048573
    · subst c
      obtain ⟨r, hr, _⟩ := OMA.Erdos1052Z11Source1048573.source_cases_of_balance
        hP hm4 he4 E h223 h1933 h5503 h13 h862117 h58321 hcP
      have eq := F3 1048573 (hP _ hcP).1 (by decide) (by decide) p hp r hr.1 hd hr.2.1
      subst p
      have hlo : 46137211 ≤ r := by
        rcases hr.2.2 with rfl | rfl | hfar
        · exact le_rfl
        · decide
        · exact (by decide : 46137211 ≤ 3739211317).trans hfar
      exact far (N := 46137211) (by decide) hlo (by cases keep524 <;> decide +kernel)
    by_cases heq676147 : c = 676147
    · subst c
      rcases OMA.Erdos1052Z11SmallSourceCutoffs.source676147_cases (hP p hp).1 (hP p hp).2 hd with rfl | hlo
      · cases keep524 <;> decide +kernel
      · exact far (N := 16227527) (by decide) hlo (by cases keep524 <;> decide +kernel)
    by_cases heq1352293 : c = 1352293
    · subst c
      exact far (N := 10818343) (by decide)
        (OMA.Erdos1052Z11SmallSourceCutoffs.source1352293_ge (hP p hp).1 (hP p hp).2 hd)
        (by cases keep524 <;> decide +kernel)
    by_cases heq466567 : c = 466567
    · subst c
      obtain ⟨r, hr, _⟩ := OMA.Erdos1052Z11Source466567.source_cases_of_balance
        hP hm4 he4 E h223 h1933 h5503 h862117 h58321 hcP
      have eq := F3 466567 (hP _ hcP).1 (by decide) (by decide) p hp r hr.1 hd hr.2.1
      subst p
      have hlo : 20528947 ≤ r := by
        rcases hr.2.2 with rfl | rfl | rfl | hfar
        · exact le_rfl
        · decide
        · decide
        · exact (by decide : 20528947 ≤ 1663777921).trans hfar
      exact far (N := 20528947) (by decide) hlo (by cases keep524 <;> decide +kernel)
    exact (hne (by simp only [weight, heq3, heq5, heq31, heq61, heq7, heq223, heq862117, heq43, heq5503, heq127, heq241, heq58321, heq967, heq1933, heq8191, heq16381, heq5323, heq117127, heq131071, heq234211, heq468421, heq524287, heq1048573, heq676147, heq1352293, heq466567, if_false])).elim
  have hB : ∀ q ∈ P, W q ≤ weight keep524 q ∧ weight keep524 q ≤ B q :=
    fun q hq => weight_bounds keep524 (hP q hq).1.two_le (fun h => by
      cases keep524
      · exact (hmiss (h ▸ hq)).elim
      · rfl)
  obtain ⟨L, hLP, hLeaf, hmain⟩ := master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight keep524) hB step
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hD (p : ℕ) (hp : p ∈ L) : 1 ≤ weight keep524 p ∧ weight keep524 p ≤ B p :=
    ⟨weight_one keep524 p (hLp p hp).1.two_le, (hB p (hLP hp)).2⟩
  have hM := mersenne_product_with524287 (weight keep524) (L := M) (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have heq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (heq ▸ hqd))) (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    (weight_one keep524)
  have hZ := OMA.Erdos1052Z11FineLeavesExtended.leaf_product (weight keep524) (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    (weight_one keep524 43 (by decide)) (weight_one keep524 241 (by decide)) (weight_one keep524 967 (by decide))
    (weight_one keep524 5323 (by decide)) (weight_one keep524 117127 (by decide)) (weight_one keep524 10307263 (by decide))
  have hsplit : ∏ p ∈ L, weight keep524 p = (∏ p ∈ M, weight keep524 p) * ∏ p ∈ Z, weight keep524 p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) (weight keep524)
  let C : ℚ := ((weight keep524 3 * weight keep524 7 * weight keep524 31 * weight keep524 127 * weight keep524 8191 * weight keep524 131071 * weight keep524 524287) * (1073741824 / 1073741822)) *
      ((weight keep524 43 * weight keep524 241 * weight keep524 967 * weight keep524 5323 * weight keep524 117127 * weight keep524 10307263) * fineRemainder)
  have hMpos : 0 ≤ (weight keep524 3 * weight keep524 7 * weight keep524 31 * weight keep524 127 * weight keep524 8191 * weight keep524 131071 * weight keep524 524287) * (1073741824 / 1073741822) := by
    have h3 : 0 ≤ weight keep524 3 := zero_le_one.trans (weight_one keep524 3 (by decide))
    have h7 : 0 ≤ weight keep524 7 := zero_le_one.trans (weight_one keep524 7 (by decide))
    have h31 : 0 ≤ weight keep524 31 := zero_le_one.trans (weight_one keep524 31 (by decide))
    have h127 : 0 ≤ weight keep524 127 := zero_le_one.trans (weight_one keep524 127 (by decide))
    have h8191 : 0 ≤ weight keep524 8191 := zero_le_one.trans (weight_one keep524 8191 (by decide))
    have h131071 : 0 ≤ weight keep524 131071 := zero_le_one.trans (weight_one keep524 131071 (by decide))
    have h524287 : 0 ≤ weight keep524 524287 := zero_le_one.trans (weight_one keep524 524287 (by decide))
    positivity
  have htot : ∏ p ∈ L, weight keep524 p ≤ C := by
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
    cases keep524 <;> decide +kernel
  exact (not_lt_of_ge (hmain.trans hcap)) hnum

/-- The 862117 branch of H1 of PR 48191 forces both 466567 and 524287,
by applying the same balance estimate with each prime missing in turn. -/
theorem required_466567_and_524287 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h1933 : 1933 ∣ n)
    (h862117 : 862117 ∣ n) : 466567 ∣ n ∧ 524287 ∣ n := by
  have h131071 := OMA.Erdos1052Z11CloseWithout131071.required_131071
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933 h862117

  have h58321 := forced_58321 h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117
  have h117127 := OMA.Erdos1052Z11Required117127.required_117127
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933 h862117
  have h234211 := OMA.Erdos1052Z11Required234211.required_234211
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933 h862117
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
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact memP (by norm_num) (by decide) (by decide) h131071
    · exact memP (by norm_num) (by decide) (by decide) h234211
  have cannot (keep524 : Bool)
      (hmiss : if keep524 then 466567 ∉ P else 524287 ∉ P) : False :=
    exclude_missing_one keep524 hP hm he hm4 hm28 he4
      (fun hP13 => h13 (dividesN hP13)) h223P h1933P
      (memP prime862117 (by decide) (by decide) h862117) h5503P
      (memP (by norm_num) (by decide) (by decide) h16381) E h58321P hC hmiss
  constructor
  · by_contra hno
    exact cannot true (fun hp => hno (dividesN hp))
  · by_contra hno
    exact cannot false (fun hp => hno (dividesN hp))

end OMA.Erdos1052Z11Required466567And524287
