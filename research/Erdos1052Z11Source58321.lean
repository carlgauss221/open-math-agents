import Erdos1052Z11Branch223Support
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source58321

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11Branch223Sieve (branchCore branch223_cutoffs_of_balance)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private supported_eleven two_dvd_succ prime862117 from Erdos1052Z11UniqueSource862117
open private small_supported_dvd sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 700000

private theorem modular_power {a d : ℕ} (h : d < 2 ^ 16) :
    (a : ZMod 58321) ^ d = (squarePower 58321 a 16 d : ZMod 58321) := by
  simpa only [Nat.cast_pow] using
    (ZMod.natCast_eq_natCast_iff (a ^ d) (squarePower 58321 a 16 d) 58321).mpr
      (squarePower_modEq 58321 a 16 d h).symm

private theorem exact_order {a d : ℕ} (hd : d < 2 ^ 16) (hd0 : d ≠ 0)
    (hdf : d.primeFactors = ({2, 3, 5} : Finset ℕ))
    (h : squarePower 58321 a 16 d = 1)
    (hproper : ∀ q ∈ ({2, 3, 5} : Finset ℕ),
      (squarePower 58321 a 16 (d / q) : ZMod 58321) ≠ 1) :
    orderOf (a : ZMod 58321) = d := by
  apply orderOf_eq_of_pow_and_pow_div_prime (Nat.pos_of_ne_zero hd0)
  · rw [modular_power hd, h, Nat.cast_one]
  intro q hq h
  have hmem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, h, hd0⟩
  rw [hdf] at hmem
  rw [modular_power (lt_of_le_of_lt (Nat.div_le_self d q) hd)]
  exact hproper q hmem

private theorem order_two : orderOf (2 : ZMod 58321) = 29160 := by
  change orderOf ((2 : ℕ) : ZMod 58321) = 29160
  apply exact_order (by decide) (by decide) (by decide +kernel) (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> decide

private theorem order_eleven : orderOf (11 : ZMod 58321) = 58320 := by
  change orderOf ((11 : ℕ) : ZMod 58321) = 58320
  apply exact_order (by decide) (by decide) (by decide +kernel) (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> decide

private theorem odd_half {t : ℕ} (h : t % 4 = 2) : ¬ 8 ∣ t * 2 := by
  rintro ⟨k, hk⟩
  omega

private theorem no_seed {a t : ℕ} (ht : t % 4 = 2) (ho : 8 ∣ orderOf (a : ZMod 58321)) :
    ¬ 58321 ∣ a ^ t + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (a ^ t + 1) 58321).mpr hd
  have hsum : (a : ZMod 58321) ^ t + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hz
  have hneg := eq_neg_of_add_eq_zero_left hsum
  have hpow : (a : ZMod 58321) ^ (t * 2) = 1 := by
    rw [pow_mul, hneg]
    norm_num
  exact odd_half ht (ho.trans (orderOf_dvd_of_pow_eq_one hpow))

private theorem prime58321 : Nat.Prime 58321 := by norm_num

theorem unique_source_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hq : 58321 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 58321 ∣ p + 1 := by
  have h2 : 8 ∣ orderOf ((2 : ℕ) : ZMod 58321) := by
    change 8 ∣ orderOf (2 : ZMod 58321)
    rw [order_two]
    decide
  have h11 : 8 ∣ orderOf ((11 : ℕ) : ZMod 58321) := by
    change 8 ∣ orderOf (11 : ZMod 58321)
    rw [order_eleven]
    decide
  have hb := no_seed hm h2
  have hr : ¬ 58321 ∣ 1 + 11 ^ e := by
    simpa only [Nat.add_comm] using (no_seed he h11)
  have hd : 58321 ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
  have hd' := (prime58321.dvd_mul.mp hd).resolve_left
    (fun h => (prime58321.dvd_mul.mp h).elim hb hr)
  obtain ⟨p, hp, hs⟩ := (prime58321.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hd'
  have F3 := (facts hP (supported_eleven (e := e)) E).2.2.1
  refine ⟨p, ⟨hp, hs⟩, ?_⟩
  intro r hr
  exact F3 58321 prime58321 (by decide) (by decide) r hr.1 p hp hr.2 hs

private def envelope : ℕ := 2 ^ 10 * 11 ^ 3 * 127

private def witnesses : List (ℕ × ℕ) := [
  (1, 7),
  (2, 3),
  (8, 3),
  (11, 3),
  (16, 11),
  (22, 7),
  (32, 3),
  (44, 3),
  (64, 7),
  (88, 5),
  (121, 163),
  (127, 7),
  (128, 3),
  (176, 3),
  (242, 3),
  (254, 3),
  (352, 383),
  (484, 7),
  (508, 5),
  (512, 3),
  (704, 3),
  (968, 3),
  (1016, 3),
  (1024, 8839),
  (1331, 3),
  (1397, 3),
  (1408, 5)]
private def witness (k : ℕ) : ℕ :=
  ((witnesses.find? (fun row => row.1 == k)).map Prod.snd).getD 0

private def goodCell (k : ℕ) : Bool :=
  if k < 1783 ∧ k ∣ envelope ∧ k ≠ 4 ∧ k ≠ 256 then
    let p := 116642 * k - 1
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
    (heq : p + 1 = 116642 * k) (hd : k ∣ envelope) : p = 466567 ∨ p = 29860351 := by
  by_contra! hn
  have r : 116642 * k - 1 = p := by simp only [← heq, Nat.add_sub_cancel]
  have h4 : k ≠ 4 := by
    rintro rfl
    exact hn.1 r.symm
  have h256 : k ≠ 256 := by
    rintro rfl
    exact hn.2 r.symm
  have hcond : k < 1783 ∧ k ∣ envelope ∧ k ≠ 4 ∧ k ≠ 256 := ⟨hk, hd, h4, h256⟩
  have hcheck := checkedCell hk
  have hd' : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [goodCell, if_pos hcond, r] using hcheck)
  exact Nat.not_prime_of_dvd_of_lt hd'.2.2 hd'.1 hd'.2.1 hp

/-- In the 862117 configuration the unique source of 58321 lies in these three ranges. -/
theorem source_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h5503 : 5503 ∈ P)
    (h862117 : 862117 ∈ P) (h58321 : 58321 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 58321 ∣ p + 1 ∧
      (p = 466567 ∨ p = 29860351 ∨ 207972685 ≤ p) := by
  obtain ⟨p, ⟨hp, hs⟩, hu⟩ := unique_source_of_balance hP hm he E h58321
  refine ⟨p, ⟨hp, hs, ?_⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩
  by_cases hlo : p < 207972685
  · obtain ⟨F1, _, F3, _, _, _, F7, F8⟩ := facts hP (supported_eleven (e := e)) E
    obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
    have h61d := sixty_one_dvd_eleven_pow_add_one he
    have h61 := F7 61 (by decide) (by decide) (by decide) h61d
    obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 2 58321) (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hs
    change p + 1 = 116642 * k at hk
    have hklo : 0 < k := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hk
    have hkhi : k < 1783 := by
      by_contra! h
      have hlarge : 207972686 ≤ 116642 * k := Nat.mul_le_mul_left 116642 h
      rw [← hk] at hlarge
      exact (by decide : ¬ 207972686 ≤ 207972685) (hlarge.trans (Nat.succ_le_of_lt hlo))
    have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
    have hpCore : p ∉ branchCore := by
      intro hp'
      simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at hs
    have avoids (q r : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
        (hr : r ∈ P) (hsource : q ∣ r + 1) (hne : ¬ 58321 ∣ r + 1) :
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
    rcases checked_source (hP p hp).1 hkhi hk hdiv with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Nat.le_of_not_gt hlo))

end OMA.Erdos1052Z11Source58321
