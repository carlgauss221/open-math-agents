import Erdos1052Z11Branch223Support
import Erdos1052Z11UniqueSource862117
import Erdos1052Z11UniqueSource16381
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source1048573

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11Branch223Sieve (branchCore branch223_cutoffs_of_balance)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private supported_eleven two_dvd_succ no_source_of_odd_period from Erdos1052Z11UniqueSource862117
open private small_supported_dvd sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

open private thirteen_dvd_seed from Erdos1052Z11UniqueSource16381

set_option maxRecDepth 16384
set_option maxHeartbeats 700000

private theorem modular_power {a d : ℕ} (h : d < 2 ^ 20) :
    (a : ZMod 1048573) ^ d = (squarePower 1048573 a 20 d : ZMod 1048573) := by
  simpa only [Nat.cast_pow] using
    (ZMod.natCast_eq_natCast_iff (a ^ d) (squarePower 1048573 a 20 d) 1048573).mpr
      (squarePower_modEq 1048573 a 20 d h).symm

private theorem exact_order {a : ℕ}
    (h : squarePower 1048573 a 20 1048572 = 1)
    (hproper : ∀ q ∈ ({2, 3, 7, 19, 73} : Finset ℕ),
      (squarePower 1048573 a 20 (1048572 / q) : ZMod 1048573) ≠ 1) :
    orderOf (a : ZMod 1048573) = 1048572 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [modular_power (by decide), h, Nat.cast_one]
  intro q hq hd
  have hmem : q ∈ Nat.primeFactors 1048572 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
  have hprod : Nat.primeFactors 1048572 = ({2, 3, 7, 19, 73} : Finset ℕ) := by decide +kernel
  rw [hprod] at hmem
  have hsmall : 1048572 / q < 2 ^ 20 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  rw [modular_power hsmall]
  exact hproper q hmem

private theorem order_two : orderOf (2 : ZMod 1048573) = 1048572 := by
  change orderOf ((2 : ℕ) : ZMod 1048573) = 1048572
  apply exact_order (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem three_dvd_index {a t : ℕ} (ha : orderOf (a : ZMod 1048573) = 1048572)
    (h : 1048573 ∣ a ^ t + 1) : 3 ∣ t := by
  have hz := (ZMod.natCast_eq_zero_iff (a ^ t + 1) 1048573).mpr h
  have hsum : (a : ZMod 1048573) ^ t + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hz
  have hneg := eq_neg_of_add_eq_zero_left hsum
  have hs : (a : ZMod 1048573) ^ (t * 2) = 1 := by
    rw [pow_mul, hneg]
    norm_num
  have hd := orderOf_dvd_of_pow_eq_one hs
  rw [ha] at hd
  exact ((by decide : Nat.Prime 3).dvd_mul.mp ((by decide : 3 ∣ 1048572).trans hd)).resolve_right
    (by decide)

private theorem source_exists_unique {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h13 : 13 ∉ P) (hq : 1048573 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 1048573 ∣ p + 1 := by
  have prime1048573 := (hP 1048573 hq).1
  obtain ⟨_, F2, F3, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) E
  have hb : ¬ 1048573 ∣ 2 ^ m + 1 := by
    intro hd
    have h3 := three_dvd_index (a := 2) order_two hd
    exact h13 (F2 13 (by decide) (by decide) (by decide)
      (thirteen_dvd_seed (by decide) (by decide) hm h3))
  have hperiod : (11 : ZMod 1048573) ^ 262143 = 1 := by
    change ((11 : ℕ) : ZMod 1048573) ^ 262143 = 1
    rw [modular_power (by decide), (by decide : squarePower 1048573 11 20 262143 = 1), Nat.cast_one]
  have hr : ¬ 1048573 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm]
    exact no_source_of_odd_period hperiod (by decide) (by decide)
  have hd : 1048573 ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
  have hd' := (prime1048573.dvd_mul.mp hd).resolve_left
    (fun h => (prime1048573.dvd_mul.mp h).elim hb hr)
  obtain ⟨p, hp, hs⟩ := (prime1048573.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hd'
  refine ⟨p, ⟨hp, hs⟩, ?_⟩
  intro r hr
  exact F3 1048573 prime1048573 (by decide) (by decide) r hr.1 p hp hr.2 hs

private def envelope : ℕ := 2 ^ 10 * 11 ^ 3 * 127

private def witnesses : List (ℕ × ℕ) := [
  (1, 5),
  (2, 3),
  (4, 7),
  (8, 3),
  (11, 3),
  (16, 5),
  (32, 3),
  (44, 3),
  (64, 13),
  (88, 7),
  (121, 5),
  (127, 131),
  (128, 3),
  (176, 3),
  (242, 3),
  (254, 3),
  (256, 5),
  (352, 19),
  (484, 197),
  (508, 7),
  (512, 3),
  (704, 3),
  (968, 3),
  (1016, 3),
  (1331, 3),
  (1397, 3),
  (1408, 307)
]

private def witness (k : ℕ) : ℕ :=
  ((witnesses.find? (fun row => row.1 == k)).map Prod.snd).getD 0

private def goodCell (k : ℕ) : Bool :=
  if k < 1783 ∧ k ∣ envelope ∧ k ≠ 22 ∧ k ≠ 1024 then
    let p := 2097146 * k - 1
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
    (heq : p + 1 = 2097146 * k) (hd : k ∣ envelope) :
    p = 46137211 ∨ p = 2147477503 := by
  by_contra! hn
  have r : 2097146 * k - 1 = p := by simp only [← heq, Nat.add_sub_cancel]
  have h22 : k ≠ 22 := by
    rintro rfl
    exact hn.1 r.symm
  have h1024 : k ≠ 1024 := by
    rintro rfl
    exact hn.2 r.symm
  have hcond : k < 1783 ∧ k ∣ envelope ∧ k ≠ 22 ∧ k ≠ 1024 :=
    ⟨hk, hd, h22, h1024⟩
  have hcheck := checkedCell hk
  have hd' : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [goodCell, if_pos hcond, r] using hcheck)
  exact Nat.not_prime_of_dvd_of_lt hd'.2.2 hd'.1 hd'.2.1 hp

/-- In this branch, the unique simple prime supplying 1048573 is one of
two specified primes or is at least 3739211317. -/
theorem source_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h5503 : 5503 ∈ P)
    (h13 : 13 ∉ P) (h862117 : 862117 ∈ P) (h58321 : 58321 ∈ P) (h1048573 : 1048573 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 1048573 ∣ p + 1 ∧
      (p = 46137211 ∨ p = 2147477503 ∨ 3739211317 ≤ p) := by
  obtain ⟨p, ⟨hp, hs⟩, hu⟩ := source_exists_unique hP hm E h13 h1048573
  refine ⟨p, ⟨hp, hs, ?_⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩
  by_cases hlo : p < 3739211317
  · obtain ⟨F1, _, F3, _, _, _, F7, F8⟩ := facts hP (supported_eleven (e := e)) E
    obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
    have h61d := sixty_one_dvd_eleven_pow_add_one he
    have h61 := F7 61 (by decide) (by decide) (by decide) h61d
    obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 2 1048573) (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hs
    change p + 1 = 2097146 * k at hk
    have hklo : 0 < k := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hk
    have hkhi : k < 1783 := by
      by_contra! h
      have hlarge : 3739211318 ≤ 2097146 * k := Nat.mul_le_mul_left 2097146 h
      rw [← hk] at hlarge
      exact (by decide : ¬ 3739211318 ≤ 3739211317) (hlarge.trans (Nat.succ_le_of_lt hlo))
    have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
    have hpCore : p ∉ branchCore := by
      intro hp'
      simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at hs
    have avoids (q r : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
        (hr : r ∈ P) (hsource : q ∣ r + 1) (hne : ¬ 1048573 ∣ r + 1) :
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

end OMA.Erdos1052Z11Source1048573
