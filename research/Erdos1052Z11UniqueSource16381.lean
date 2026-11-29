import Erdos1052Z11Branch223Support
import Erdos1052Z11UniqueSource862117

namespace OMA.Erdos1052Z11UniqueSource16381

open scoped BigOperators
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11Branch223Sieve (branchCore branch223_cutoffs_of_balance)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

private theorem modular_power {a d : ℕ} (h : d < 2 ^ 14) :
    (a : ZMod 16381) ^ d = (squarePower 16381 a 14 d : ZMod 16381) := by
  simpa only [Nat.cast_pow] using
    (ZMod.natCast_eq_natCast_iff (a ^ d) (squarePower 16381 a 14 d) 16381).mpr
      (squarePower_modEq 16381 a 14 d h).symm

private theorem exact_order {a : ℕ}
    (h : squarePower 16381 a 14 16380 = 1)
    (hproper : ∀ q ∈ ({2, 3, 5, 7, 13} : Finset ℕ),
      (squarePower 16381 a 14 (16380 / q) : ZMod 16381) ≠ 1) :
    orderOf (a : ZMod 16381) = 16380 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [modular_power (by decide), h, Nat.cast_one]
  intro q hq hd
  have hmem : q ∈ Nat.primeFactors 16380 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
  have hprod : Nat.primeFactors 16380 = ({2, 3, 5, 7, 13} : Finset ℕ) := by decide +kernel
  rw [hprod] at hmem
  have hsmall : 16380 / q < 2 ^ 14 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  rw [modular_power hsmall]
  exact hproper q hmem

private theorem order_two : orderOf (2 : ZMod 16381) = 16380 := by
  change orderOf ((2 : ℕ) : ZMod 16381) = 16380
  apply exact_order (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem order_eleven : orderOf (11 : ZMod 16381) = 16380 := by
  change orderOf ((11 : ℕ) : ZMod 16381) = 16380
  apply exact_order (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem three_dvd_index {a t : ℕ} (ha : orderOf (a : ZMod 16381) = 16380)
    (h : 16381 ∣ a ^ t + 1) : 3 ∣ t := by
  have hz := (ZMod.natCast_eq_zero_iff (a ^ t + 1) 16381).mpr h
  have hsum : (a : ZMod 16381) ^ t + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hz
  have hneg := eq_neg_of_add_eq_zero_left hsum
  have hs : (a : ZMod 16381) ^ (t * 2) = 1 := by
    rw [pow_mul, hneg]
    norm_num
  have hd := orderOf_dvd_of_pow_eq_one hs
  rw [ha] at hd
  exact ((by decide : Nat.Prime 3).dvd_mul.mp ((by decide : 3 ∣ 16380).trans hd)).resolve_right
    (by decide)

private theorem thirteen_dvd_seed {a t : ℕ}
    (ha : a ^ 12 % 13 = 1) (hb : a ^ 6 % 13 = 12)
    (ht : t % 4 = 2) (ht3 : 3 ∣ t) : 13 ∣ a ^ t + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, t = 12 * j + 6 := ⟨t / 12, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, ha, hb]
  simp

private theorem prime16381 : Nat.Prime 16381 := by norm_num

/-- If 13 is absent, neither term with an exponent greater than one can supply
16381. Its sole supplier is a simple prime. -/
theorem unique_source_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h13 : 13 ∉ P) (hq : 16381 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 16381 ∣ p + 1 := by
  obtain ⟨_, F2, F3, _, _, _, F7, _⟩ := facts hP (supported_eleven (e := e)) E
  have hb : ¬ 16381 ∣ 2 ^ m + 1 := by
    intro hd
    have h3 := three_dvd_index (a := 2) order_two hd
    exact h13 (F2 13 (by decide) (by decide) (by decide) (thirteen_dvd_seed (by decide) (by decide) hm h3))
  have hr : ¬ 16381 ∣ 1 + 11 ^ e := by
    intro hd
    have h3 := three_dvd_index (a := 11) order_eleven (by simpa only [Nat.add_comm] using hd)
    have hc := thirteen_dvd_seed (a := 11) (by decide) (by decide) he h3
    exact h13 (F7 13 (by decide) (by decide) (by decide) (by simpa only [Nat.add_comm] using hc))
  have hd : 16381 ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
  have hd' := (prime16381.dvd_mul.mp hd).resolve_left
    (fun h => (prime16381.dvd_mul.mp h).elim hb hr)
  obtain ⟨p, hp, hs⟩ := (prime16381.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hd'
  refine ⟨p, ⟨hp, hs⟩, ?_⟩
  intro q hq
  exact F3 16381 prime16381 (by decide) (by decide) q hq.1 p hp hq.2 hs

private def factorWitness : ℕ → ℕ
  | 1 => 181
  | 2 => 3
  | 4 => 7
  | 7 => 13
  | 8 => 3
  | 11 => 3
  | 13 => 5
  | 14 => 3
  | 16 => 19
  | 17 => 3
  | _ => 0

private def goodCell (k : ℕ) : Bool :=
  if 0 < k ∧ ¬ 3 ∣ k ∧ ¬ 5 ∣ k ∧ k ≠ 19 then
    let p := 32762 * k - 1
    let d := factorWitness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem smallChecked : (List.range 22).all goodCell = true := by decide +kernel

/-- In the 223 branch all simple suppliers of 16381 are at least 720763. -/
theorem source_ge720763 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h223 : 223 ∈ P) (hp : p ∈ P) (hs : 16381 ∣ p + 1) : 720763 ≤ p := by
  by_contra! hbound
  have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 2 16381) (two_dvd_succ hodd) hs
  change p + 1 = 32762 * k at hk
  have lo : 0 < k := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hk
  have hi : k < 22 := by
    by_contra! h
    have hlarge : 720764 ≤ 32762 * k := Nat.mul_le_mul_left 32762 h
    rw [← hk] at hlarge
    exact (by decide : ¬ 720764 ≤ 720763) (hlarge.trans (Nat.succ_le_of_lt hbound))
  have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have hg3 : ¬ 3 ∣ k := by
    intro h
    have hq := h3 p hp (h.trans hdk)
    exact (by decide : ¬ 16381 ∣ (5 + 1 : ℕ)) (hq ▸ hs)
  have hg5 : ¬ 5 ∣ k := fun h => h5 p hp (h.trans hdk)
  have hg19 : k ≠ 19 := by
    rintro rfl
    have F1 := (facts hP (supported_eleven (e := e)) E).1
    have hmem := F1 19 (by decide) (by decide) (by decide) p hp hdk
    have hb := (branch223_cutoffs_of_balance hP hm he h223 E).1 19 hmem (by decide)
    exact (by decide : ¬ 1783 ≤ 19) hb
  have good : goodCell k = true := List.all_eq_true.mp smallChecked k (List.mem_range.mpr hi)
  have r : 32762 * k - 1 = p := by simp only [← hk, Nat.add_sub_cancel]
  have hcond : 0 < k ∧ ¬ 3 ∣ k ∧ ¬ 5 ∣ k ∧ k ≠ 19 := ⟨lo, hg3, hg5, hg19⟩
  have hfac : 1 < factorWitness k ∧ factorWitness k < p ∧ factorWitness k ∣ p :=
    of_decide_eq_true (by simpa only [goodCell, if_pos hcond, r] using good)
  exact Nat.not_prime_of_dvd_of_lt hfac.2.2 hfac.1 hfac.2.1 (hP p hp).1

/-- A direct consequence for the divisor 16381 in the branch with 13 absent. -/
theorem unique_source {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (h13 : ¬ 13 ∣ n) (h223 : 223 ∣ n) (h16381 : 16381 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 16381 ∣ p + 1 ∧ 720763 ≤ p := by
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
  obtain ⟨p, hp, hu⟩ := unique_source_of_balance hP hm he E
    (fun ht => h13 (Nat.dvd_of_mem_primeFactors (memN ht)))
    (memP prime16381 (by decide) (by decide) h16381)
  have hp11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hp.1).2
  have hb := source_ge720763 hP hm he E (memP (by decide) (by decide) (by decide) h223) hp.1 hp.2
  refine ⟨p, ⟨(hP p hp.1).1, Nat.dvd_of_mem_primeFactors (memN hp.1),
    hsimple p (memN hp.1) (hP p hp.1).2 hp11, hp.2, hb⟩, ?_⟩
  intro q hq
  have hq2 : q ≠ 2 := fun eq => (by decide : ¬ 16381 ∣ (2 + 1 : ℕ)) (eq ▸ hq.2.2.2.1)
  have hq11 : q ≠ 11 := fun eq => (by decide : ¬ 16381 ∣ (11 + 1 : ℕ)) (eq ▸ hq.2.2.2.1)
  exact hu q ⟨memP hq.1 hq2 hq11 hq.2.1, hq.2.2.2.1⟩

end OMA.Erdos1052Z11UniqueSource16381
