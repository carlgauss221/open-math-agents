import Erdos1052Z11Branch223Support
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source862117Sieve
open scoped BigOperators
open private source_cofactor cofactor_pos supported_eleven prime862117 from Erdos1052Z11UniqueSource862117
open OMA.Erdos1052Z11UniqueSource862117 (simple_source lower_bound)
open OMA.Erdos1052Z11Branch223Sieve
  (branchCore branch223_cutoffs_of_balance successorEnvelope successor_dvd_envelope_of_supported)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxRecDepth 16384
set_option maxHeartbeats 400000

private def witnesses : List (ℕ × ℕ) := [
  (1, 7),
  (2, 3),
  (4, 5),
  (8, 3),
  (11, 3),
  (22, 7),
  (32, 3),
  (43, 7),
  (44, 3),
  (64, 5),
  (86, 3),
  (88, 47),
  (121, 17),
  (127, 7),
  (128, 3),
  (172, 17),
  (176, 3),
  (241, 19),
  (242, 3),
  (254, 3),
  (256, 787),
  (344, 3),
  (473, 3),
  (482, 3),
  (484, 5),
  (508, 11),
  (512, 3),
  (688, 18839),
  (704, 3),
  (946, 7),
  (964, 5),
  (968, 3),
  (1016, 3),
  (1024, 5),
  (1331, 3),
  (1376, 3),
  (1397, 3),
  (1408, 7)]

private def witness (k : ℕ) : ℕ :=
  ((witnesses.find? (fun row => row.1 == k)).map Prod.snd).getD 0

private def goodCell (k : ℕ) : Bool :=
  if k < 1783 ∧ k ∣ successorEnvelope ∧ ¬ 223 ∣ k ∧ ¬ 967 ∣ k ∧ k ≠ 16 ∧ k ≠ 352 then
    let p := 1724234 * k - 1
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
    (heq : p + 1 = 1724234 * k) (hd : k ∣ successorEnvelope)
    (h223 : ¬ 223 ∣ k) (h967 : ¬ 967 ∣ k) : p = 27587743 ∨ p = 606930367 := by
  by_contra! hn
  have r : 1724234 * k - 1 = p := by simp only [← heq, Nat.add_sub_cancel]
  have h16 : k ≠ 16 := by
    rintro rfl
    exact hn.1 r.symm
  have h352 : k ≠ 352 := by
    rintro rfl
    exact hn.2 r.symm
  have hcond : k < 1783 ∧ k ∣ successorEnvelope ∧ ¬ 223 ∣ k ∧ ¬ 967 ∣ k ∧
      k ≠ 16 ∧ k ≠ 352 := ⟨hk, hd, h223, h967, h16, h352⟩
  have hcheck := checkedCell hk
  have hd' : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [goodCell, if_pos hcond, r] using hcheck)
  exact Nat.not_prime_of_dvd_of_lt hd'.2.2 hd'.1 hd'.2.1 hp

private theorem sixty_one_dvd_seed {e : ℕ} (he : e % 4 = 2) :
    61 ∣ 1 + 11 ^ e := by
  obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 2 := ⟨e / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- The simple sources of the prime 862117 in the 223 branch, up to a
cutoff far above the previously checked supplies of 1933. -/
theorem simple_source_candidates_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h862117 : 862117 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hs : 862117 ∣ p + 1) :
    p = 27587743 ∨ p = 606930367 ∨ 3074309221 ≤ p := by
  by_cases hlo : p < 3074309221
  · obtain ⟨F1, _, F3, _, _, _, F7, F8⟩ := facts hP (supported_eleven (e := e)) E
    obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
    have h61d := sixty_one_dvd_seed he
    have h61 := F7 61 (by decide) (by decide) (by decide) h61d
    obtain ⟨k, hk⟩ := source_cofactor (hP p hp).1 (hP p hp).2 hs
    have hklo := cofactor_pos hk
    have hkhi : k < 1783 := by
      by_contra! h
      have hlarge : 3074309222 ≤ 1724234 * k := Nat.mul_le_mul_left 1724234 h
      rw [← hk] at hlarge
      exact (by decide : ¬ 3074309222 ≤ 3074309221) (hlarge.trans (Nat.succ_le_of_lt hlo))
    have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
    have hpCore : p ∉ branchCore := by
      intro hp'
      simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at hs
    have h223block : ¬ 223 ∣ k := by
      intro hq
      have hp' := F3 223 (by decide) (by decide) (by decide) p hp 862117 h862117
        (hq.trans hdk) (by decide)
      subst p
      norm_num at hs
    have h967block : ¬ 967 ∣ k := by
      intro hq
      have hp' := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933
        (hq.trans hdk) (by decide)
      subst p
      norm_num at hs
    have hd : k ∣ successorEnvelope := by
      refine successor_dvd_envelope_of_supported hklo (Nat.lt_trans hkhi (by decide)) ?_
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
        have qle := Nat.le_of_dvd hklo hqk
        exact (not_le_of_gt hkhi) (low.trans qle)
      have cases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
          q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 := by simpa [branchCore] using hqC
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hpCore (h3 p hp hqd ▸ (by decide : 5 ∈ branchCore))).elim
      · exact (h5 p hp hqd).elim
      · exact (hpCore (F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hqd
          (by decide) ▸ (by decide : 223 ∈ branchCore))).elim
      · exact (hpCore (F3 31 (by decide) (by decide) (by decide) p hp 61 h61 hqd
          (by decide) ▸ (by decide : 61 ∈ branchCore))).elim
      · decide
      · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hqd).elim
      · decide
      · decide
      · decide
      · decide
    rcases checked_source (hP p hp).1 hkhi hk hd h223block h967block with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Nat.le_of_not_gt hlo))

/-- The unique simple supplier of 862117 in the 1933 branch is one of
two explicit primes below 3074309221. -/
theorem simple_source_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (h223 : 223 ∣ n) (h1933 : 1933 ∣ n) (h862117 : 862117 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 862117 ∣ p + 1 ∧
      (p = 27587743 ∨ p = 606930367 ∨ 3074309221 ≤ p) := by
  obtain ⟨p, hp, hu⟩ := simple_source h hS he hm h862117
  obtain ⟨hz, hsimple⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzP : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hz, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzP (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hp2 : p ≠ 2 := Ne.symm (Nat.ne_of_lt (lt_of_lt_of_le (by decide : 2 < 27587743) hp.2.2.2.2))
  have hp11 : p ≠ 11 := Ne.symm (Nat.ne_of_lt (lt_of_lt_of_le (by decide : 11 < 27587743) hp.2.2.2.2))
  have hcases := simple_source_candidates_of_balance hP hm he E
    (memP (by decide) (by decide) (by decide) h223)
    (memP (by decide) (by decide) (by decide) h1933)
    (memP prime862117 (by decide) (by decide) h862117)
    (memP hp.1 hp2 hp11 hp.2.1) hp.2.2.2.1
  refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hcases⟩, ?_⟩
  intro q hq
  have hq2 : q ≠ 2 := by
    intro heq
    subst q
    exact (by decide : ¬ 862117 ∣ 2 + 1) hq.2.2.2.1
  exact hu q ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, lower_bound hq.1 hq2 hq.2.2.2.1⟩

end OMA.Erdos1052Z11Source862117Sieve
