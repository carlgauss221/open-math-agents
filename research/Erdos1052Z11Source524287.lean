import Erdos1052Z11Branch223Support
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11Branch223Sieve (branchCore branch223_cutoffs_of_balance)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private supported_eleven two_dvd_succ no_source_of_odd_period from Erdos1052Z11UniqueSource862117
open private small_supported_dvd sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 700000

private theorem period_one {a d : ℕ} (hd : d < 2 ^ 18)
    (h : squarePower 524287 a 18 d = 1) : (a : ZMod 524287) ^ d = 1 := by
  have hm := (squarePower_modEq 524287 a 18 d hd).symm
  rw [h] at hm
  simpa only [Nat.cast_pow, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff (a ^ d) 1 524287).mpr hm

private theorem source_exists_unique {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hq : 524287 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 524287 ∣ p + 1 := by
  have prime524287 := (hP 524287 hq).1
  have hb : ¬ 524287 ∣ 2 ^ m + 1 :=
    no_source_of_odd_period (period_one (a := 2) (d := 19) (by decide) (by decide))
      (by decide) (by decide)
  have hr : ¬ 524287 ∣ 1 + 11 ^ e := by
    have hseed : ¬ 524287 ∣ 121 ^ (e / 2) + 1 :=
      no_source_of_odd_period (period_one (a := 121) (d := 262143) (by decide) (by decide))
        (by decide) (by decide)
    have hE : 2 * (e / 2) = e := by omega
    rw [show (121 : ℕ) = 11 ^ 2 by decide, ← pow_mul, hE, Nat.add_comm] at hseed
    exact hseed
  have hd : 524287 ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
  have hd' := (prime524287.dvd_mul.mp hd).resolve_left
    (fun h => (prime524287.dvd_mul.mp h).elim hb hr)
  obtain ⟨p, hp, hs⟩ := (prime524287.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hd'
  have F3 := (facts hP (supported_eleven (e := e)) E).2.2.1
  refine ⟨p, ⟨hp, hs⟩, ?_⟩
  intro r hr
  exact F3 524287 prime524287 (by decide) (by decide) r hr.1 p hp hr.2 hs

private def envelope : ℕ := 2 ^ 10 * 11 ^ 3 * 127

private def witnesses : List (ℕ × ℕ) := [
  (2, 3),
  (4, 5),
  (8, 3),
  (11, 3),
  (22, 149),
  (32, 3),
  (44, 3),
  (64, 5),
  (88, 7),
  (121, 23),
  (127, 109),
  (128, 3),
  (176, 3),
  (242, 3),
  (254, 3),
  (256, 7),
  (352, 19),
  (484, 5),
  (508, 7),
  (512, 3),
  (704, 3),
  (968, 3),
  (1016, 3),
  (1024, 5),
  (1331, 3),
  (1397, 3)]

private def witness (k : ℕ) : ℕ :=
  ((witnesses.find? (fun row => row.1 == k)).map Prod.snd).getD 0

private def goodCell (k : ℕ) : Bool :=
  if k < 1783 ∧ k ∣ envelope ∧ k ≠ 1 ∧ k ≠ 16 ∧ k ≠ 1408 then
    let p := 1048574 * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def block (j : ℕ) : Bool := (List.range 256).all (fun k => goodCell (256 * j + k))

private theorem block0 : block 0 = true := by decide +kernel
private theorem block1 : block 1 = true := by decide +kernel
private theorem block2 : block 2 = true := by decide +kernel
private theorem block3 : block 3 = true := by decide +kernel
private theorem block4 : block 4 = true := by decide +kernel
private theorem block5 : block 5 = true := by decide +kernel
private theorem block6 : block 6 = true := by decide +kernel
private theorem checkedCell {k : ℕ} (hk : k < 1783) : goodCell k = true := by
  have cases : k / 256 = 0 ∨ k / 256 = 1 ∨ k / 256 = 2 ∨ k / 256 = 3 ∨
      k / 256 = 4 ∨ k / 256 = 5 ∨ k / 256 = 6 := by omega
  have step {j : ℕ} (hj : block j = true) (h : k / 256 = j) : goodCell k = true := by
    have hmod : k % 256 ∈ List.range 256 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have hvalue := List.all_eq_true.mp hj (k % 256) hmod
    have hk' : 256 * j + k % 256 = k := by rw [← h]; exact Nat.div_add_mod _ _
    simpa only [hk'] using hvalue
  rcases cases with h | h | h | h | h | h | h
  · exact step block0 h
  · exact step block1 h
  · exact step block2 h
  · exact step block3 h
  · exact step block4 h
  · exact step block5 h
  · exact step block6 h

private theorem checked_source {p k : ℕ} (hp : p.Prime) (hk : k < 1783)
    (heq : p + 1 = 1048574 * k) (hd : k ∣ envelope) :
    p = 1048573 ∨ p = 16777183 ∨ p = 1476392191 := by
  by_contra! hn
  have r : 1048574 * k - 1 = p := by simp only [← heq, Nat.add_sub_cancel]
  have h1 : k ≠ 1 := by
    rintro rfl
    exact hn.1 r.symm
  have h16 : k ≠ 16 := by
    rintro rfl
    exact hn.2.1 r.symm
  have h1408 : k ≠ 1408 := by
    rintro rfl
    exact hn.2.2 r.symm
  have hcond : k < 1783 ∧ k ∣ envelope ∧ k ≠ 1 ∧ k ≠ 16 ∧ k ≠ 1408 :=
    ⟨hk, hd, h1, h16, h1408⟩
  have hcheck := checkedCell hk
  have hd' : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [goodCell, if_pos hcond, r] using hcheck)
  exact Nat.not_prime_of_dvd_of_lt hd'.2.2 hd'.1 hd'.2.1 hp

/-- In the 862117 configuration the unique source of 524287 has three possibilities below 1869607441. -/
theorem source_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h5503 : 5503 ∈ P)
    (h862117 : 862117 ∈ P) (h58321 : 58321 ∈ P) (h524287 : 524287 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 524287 ∣ p + 1 ∧
      (p = 1048573 ∨ p = 16777183 ∨ p = 1476392191 ∨ 1869607441 ≤ p) := by
  obtain ⟨p, ⟨hp, hs⟩, hu⟩ := source_exists_unique hP he E h524287
  refine ⟨p, ⟨hp, hs, ?_⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩
  by_cases hlo : p < 1869607441
  · obtain ⟨F1, _, F3, _, _, _, F7, F8⟩ := facts hP (supported_eleven (e := e)) E
    obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
    have h61d := sixty_one_dvd_eleven_pow_add_one he
    have h61 := F7 61 (by decide) (by decide) (by decide) h61d
    obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 2 524287) (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hs
    change p + 1 = 1048574 * k at hk
    have hklo : 0 < k := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hk
    have hkhi : k < 1783 := by
      by_contra! h
      have hlarge : 1869607442 ≤ 1048574 * k := Nat.mul_le_mul_left 1048574 h
      rw [← hk] at hlarge
      exact (by decide : ¬ 1869607442 ≤ 1869607441) (hlarge.trans (Nat.succ_le_of_lt hlo))
    have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
    have hpCore : p ∉ branchCore := by
      intro hp'
      simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at hs
    have avoids (q r : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
        (hr : r ∈ P) (hsource : q ∣ r + 1) (hne : ¬ 524287 ∣ r + 1) :
        ¬ q ∣ k := by
      intro hd
      have heq := F3 q hq hq2 (by simpa using hq11) p hp r hr (hd.trans hdk) hsource
      exact hne (heq ▸ hs)
    have hdiv : k ∣ envelope := by
      refine small_supported_dvd hklo (hkhi.trans (by decide)) (by decide) (by decide) (by decide) ?_
      intro q hq hqk
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      by_cases hq11 : q = 11
      · exact Or.inr (Or.inl hq11)
      have hqd := hqk.trans hdk
      have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
      have hqC : q ∈ branchCore := by
        by_contra hno
        have low := (branch223_cutoffs_of_balance hP hm he h223 E).1 q hqP hno
        exact (not_le_of_gt hkhi) (low.trans (Nat.le_of_dvd hklo hqk))
      have cases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
          q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 := by simpa [branchCore] using hqC
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hpCore (h3 p hp hqd ▸ (by decide : 5 ∈ branchCore))).elim
      · exact (h5 p hp hqd).elim
      · exact (avoids 7 223 (by decide) (by decide) (by decide) h223 (by decide) (by decide) hqk).elim
      · exact (avoids 31 61 (by decide) (by decide) (by decide) h61 (by decide) (by decide) hqk).elim
      · exact (avoids 43 5503 (by decide) (by decide) (by decide) h5503 (by decide) (by decide) hqk).elim
      · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hqd).elim
      · exact Or.inr (Or.inr (by decide))
      · exact (avoids 223 862117 (by decide) (by decide) (by decide) h862117 (by decide) (by decide) hqk).elim
      · exact (avoids 241 58321 (by decide) (by decide) (by decide) h58321 (by decide) (by decide) hqk).elim
      · exact (avoids 967 1933 (by decide) (by decide) (by decide) h1933 (by decide) (by decide) hqk).elim
    rcases checked_source (hP p hp).1 hkhi hk hdiv with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Nat.le_of_not_gt hlo)))

end OMA.Erdos1052Z11Source524287
