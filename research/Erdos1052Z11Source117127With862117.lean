import Erdos1052Z11Source117127Exists
import Erdos1052Z11Branch223Support
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source117127With862117

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11Branch223Sieve (branchCore branch223_cutoffs_of_balance)
open OMA.Erdos1052Z11Source117127Exists (source_117127_exists_unique_of_balance)
open private supported_eleven two_dvd_succ prime862117 from Erdos1052Z11UniqueSource862117
open private small_supported_dvd sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 700000

private def envelope : ℕ := 2 ^ 10 * 11 ^ 3 * 127

private def witnesses : List (ℕ × ℕ) := [
  (1, 433),
  (2, 3),
  (4, 5),
  (8, 3),
  (11, 3),
  (16, 11),
  (22, 23),
  (32, 3),
  (44, 3),
  (64, 5),
  (88, 229),
  (121, 241),
  (127, 19),
  (128, 3),
  (176, 3),
  (242, 3),
  (254, 3),
  (256, 53),
  (484, 5),
  (508, 773),
  (512, 3),
  (704, 3),
  (968, 3),
  (1016, 3),
  (1024, 5),
  (1331, 3),
  (1397, 3),
  (1408, 17)]

private def witness (k : ℕ) : ℕ :=
  ((witnesses.find? (fun row => row.1 == k)).map Prod.snd).getD 0

private def goodCell (k : ℕ) : Bool :=
  if k < 1783 ∧ k ∣ envelope ∧ k ≠ 352 then
    let p := 234254 * k - 1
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
    (heq : p + 1 = 234254 * k) (hd : k ∣ envelope) : p = 82457407 := by
  by_contra hne
  have r : 234254 * k - 1 = p := by simp only [← heq, Nat.add_sub_cancel]
  have h352 : k ≠ 352 := by
    rintro rfl
    exact hne r.symm
  have hcond : k < 1783 ∧ k ∣ envelope ∧ k ≠ 352 := ⟨hk, hd, h352⟩
  have hcheck := checkedCell hk
  have hd' : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [goodCell, if_pos hcond, r] using hcheck)
  exact Nat.not_prime_of_dvd_of_lt hd'.2.2 hd'.1 hd'.2.1 hp

/-- In the 862117 configuration the unique source of 117127 is either 82457407 or at least 417674881. -/
theorem source_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h5503 : 5503 ∈ P)
    (h862117 : 862117 ∈ P) (h58321 : 58321 ∈ P) (h117127 : 117127 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 117127 ∣ p + 1 ∧
      (p = 82457407 ∨ 417674881 ≤ p) := by
  obtain ⟨p, ⟨hp, hs⟩, hu⟩ := source_117127_exists_unique_of_balance hP E h117127
  refine ⟨p, ⟨hp, hs, ?_⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩
  by_cases hlo : p < 417674881
  · obtain ⟨F1, _, F3, _, _, _, F7, F8⟩ := facts hP (supported_eleven (e := e)) E
    obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
    have h61d := sixty_one_dvd_eleven_pow_add_one he
    have h61 := F7 61 (by decide) (by decide) (by decide) h61d
    obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 2 117127) (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hs
    change p + 1 = 234254 * k at hk
    have hklo : 0 < k := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hk
    have hkhi : k < 1783 := by
      by_contra! h
      have hlarge : 417674882 ≤ 234254 * k := Nat.mul_le_mul_left 234254 h
      rw [← hk] at hlarge
      exact (by decide : ¬ 417674882 ≤ 417674881) (hlarge.trans (Nat.succ_le_of_lt hlo))
    have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
    have hpCore : p ∉ branchCore := by
      intro hp'
      simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at hs
    have avoids (q r : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
        (hr : r ∈ P) (hsource : q ∣ r + 1) (hne : ¬ 117127 ∣ r + 1) :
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
    exact Or.inl (checked_source (hP p hp).1 hkhi hk hdiv)
  · exact Or.inr (Nat.le_of_not_gt hlo)

end OMA.Erdos1052Z11Source117127With862117
