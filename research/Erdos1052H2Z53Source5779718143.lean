import Erdos1052H2Z53Source176383
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open private core_with_430783_subset from Erdos1052H2Z53CutoffWith430783

private def allowedOdd : Finset ℕ := {13567, 53887, 131071, 430783, 433981, 524287}

private def cofactorChoice : Fin 7 → ℕ := ![1, 13567, 53887, 131071, 430783, 433981, 524287]

private def smallSources : Finset ℕ :=
  {739803922303, 78419215764223, 156826872092161, 2491613372574727}

-- For each admissible pair (power of 53, odd cofactor), list proper divisors by power of 2.
private def divisorRow (j c : ℕ) : Array ℕ :=
  match j, c with
  | 0, 0 => #[0, 5, 3, 147607, 3, 5, 3, 0, 3, 5, 3, 19, 3, 5, 3, 47, 3, 5, 3, 149, 3]
  | 1, 0 => #[0, 3, 5, 3, 11, 3, 5, 3, 0, 3, 5, 3, 281, 3, 5]
  | 2, 0 => #[0, 23, 3, 5, 3, 877, 3, 5, 3, 277]
  | 3, 0 => #[0, 3, 11, 3]
  | 0, 1 => #[0, 0, 3, 59, 3, 41, 3]
  | 1, 1 => #[0, 3]
  | 0, 2 => #[0, 367, 3, 0, 3]
  | 0, 3 => #[0, 5, 3, 19]
  | 0, 4 => #[0, 17]
  | 0, 5 => #[0, 5]
  | 0, 6 => #[0, 29]
  | _, _ => #[]

private def checkedCell (i : Fin 21) (j : Fin 4) (c : Fin 7) : Bool :=
  let k := 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c
  let p := 5779718143 * k - 1
  let d := (divisorRow j c).getD i 0
  if 0 < (i : ℕ) ∧ k < 1460174 ∧ p ∉ smallSources then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (i : Fin 21) : Bool :=
  (List.finRange 4).all fun j => (List.finRange 7).all fun c => checkedCell i j c

set_option maxRecDepth 16384 in
private theorem checked_rows (i : Fin 21) : checkedRow i = true := by
  fin_cases i <;> rfl

private theorem prime_successor_mem_smallSources
    (i : Fin 21) (j : Fin 4) (c : Fin 7) (hi : 0 < (i : ℕ))
    (hk : 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c < 1460174)
    {p : ℕ} (hp : p.Prime)
    (hEq : p = 5779718143 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c) - 1) :
    p ∈ smallSources := by
  by_contra hn
  have hrow := checked_rows i
  simp only [checkedRow, List.all_eq_true] at hrow
  have hcell := hrow j (by simp) c (by simp)
  rw [hEq] at hn
  have hguard : 0 < (i : ℕ) ∧
      2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c < 1460174 ∧
      5779718143 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c) - 1 ∉ smallSources :=
    ⟨hi, hk, hn⟩
  simp only [checkedCell, if_pos hguard, decide_eq_true_eq] at hcell
  exact Nat.not_prime_of_dvd_of_lt hcell.2.2 hcell.1 hcell.2.1 (hEq ▸ hp)

private theorem checked_cofactors :
    ∀ D ∈ allowedOdd.powerset, ∏ r ∈ D, r < 730087 →
      ∃ c : Fin 7, cofactorChoice c = ∏ r ∈ D, r := by
  decide

private theorem small_supplier_cases {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : coreWith430783And176383Conditional ⊆ P)
    (hCut : ∀ r ∈ P, r ∉ coreWith430783And176383Conditional → 730087 ≤ r)
    (hq : 5779718143 ∈ P) (hp : p ∈ P) (hd : 5779718143 ∣ p + 1)
    (hsmall : p < 8439394159736881) :
    p ∈ smallSources := by
  classical
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 1460174 := by clear * - hsmall hk; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hbig : 11559436285 ≤ p := by
    have hk2 := Nat.le_of_dvd hkpos hkEven
    clear * - hk hk2
    omega
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  let D := k.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 53)
  have hD : D ⊆ allowedOdd := by
    intro r hrD
    obtain ⟨hrF, hr2, hr53⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hrk, _⟩ := Nat.mem_primeFactors.mp hrF
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 5779718143
    have h2r := (hr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ coreWith430783And176383Conditional := by
      by_contra hn
      have hlow := hCut r hrP hn
      clear * - hlow hrSmall hlim
      omega
    have assigned_supplier {s : ℕ} (hs : s ∈ P) (hsd : r ∣ s + 1)
        (hsSmall : s < 11559436285) : False := by
      have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp s hs hrd hsd
      exact (not_lt_of_ge hbig) (heq.symm ▸ hsSmall)
    have hcases : r ∈ allowedOdd ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨
        r = 211 ∨ r = 421 ∨ r = 3391 ∨ r = 6781 ∨ r = 176383 ∨ r = 216991 := by
      have h := (show ∀ q ∈ coreWith430783And176383Conditional,
          q ∈ allowedOdd ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 127 ∨
          q = 211 ∨ q = 421 ∨ q = 3391 ∨ q = 6781 ∨ q = 176383 ∨ q = 216991 by decide)
      exact h r hrCore
    rcases hcases with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h
    · exact (assigned_supplier (hCore (by decide : 5 ∈ _)) (by decide) (by decide)).elim
    · exact (h5no p hp hrd).elim
    · exact (assigned_supplier (hCore (by decide : 13 ∈ _)) (by decide) (by decide)).elim
    · exact (assigned_supplier (hCore (by decide : 176383 ∈ _)) (by decide) (by decide)).elim
    · exact (assigned_supplier (hCore (by decide : 430783 ∈ _)) (by decide) (by decide)).elim
    · exact (assigned_supplier (hCore (by decide : 421 ∈ _)) (by decide) (by decide)).elim
    · exact (assigned_supplier (hCore (by decide : 53887 ∈ _)) (by decide) (by decide)).elim
    · exact (assigned_supplier (hCore (by decide : 6781 ∈ _)) (by decide) (by decide)).elim
    · exact (assigned_supplier (hCore (by decide : 216991 ∈ _)) (by decide) (by decide)).elim
    · exact (assigned_supplier hq (by decide) (by decide)).elim
    · exact (assigned_supplier (hCore (by decide : 433981 ∈ _)) (by decide) (by decide)).elim
  have hsub : k.primeFactors ⊆ insert 2 (insert 53 D) := by
    intro r hr
    by_cases hr2 : r = 2
    · simp [hr2]
    by_cases hr53 : r = 53
    · simp [hr53]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_filter.mpr ⟨hr, hr2, hr53⟩))))
  have hk0 : k ≠ 0 := Nat.ne_of_gt hkpos
  have heach : ∀ r ∈ D, k.factorization r = 1 := by
    intro r hrD
    obtain ⟨hrF, hr2, hr53⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hrk, _⟩ := Nat.mem_primeFactors.mp hrF
    have hge := (hr.dvd_iff_one_le_factorization hk0).mp hrk
    have hlt : k.factorization r < 2 := by
      by_contra! h
      have hdiv := (hr.pow_dvd_iff_le_factorization hk0).mpr h
      have hrd : r ^ 2 ∣ p + 1 := hk.symm ▸ hdiv.mul_left 5779718143
      exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp (by simpa only [pow_two] using hrd)
    clear * - hge hlt
    omega
  have h2D : 2 ∉ insert 53 D := by simp [D]
  have h53D : 53 ∉ D := by simp [D]
  have hprod : ∏ r ∈ D, r ^ k.factorization r = ∏ r ∈ D, r :=
    Finset.prod_congr rfl (fun r hr => by rw [heach r hr, pow_one])
  have hform : 2 ^ k.factorization 2 * 53 ^ k.factorization 53 * ∏ r ∈ D, r = k := by
    calc
      _ = ∏ r ∈ insert 2 (insert 53 D), r ^ k.factorization r := by
        rw [Finset.prod_insert h2D, Finset.prod_insert h53D, ← mul_assoc, hprod]
      _ = ∏ r ∈ k.primeFactors, r ^ k.factorization r := by
        symm
        apply Finset.prod_subset hsub
        intro r _ hr
        have hz : k.factorization r = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hr
        rw [hz, pow_zero]
      _ = k := (Nat.prod_primeFactors_pow_factorization hk0).symm
  have hi1 : 1 ≤ k.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hk0).mp hkEven
  have h2i : 2 ≤ 2 ^ k.factorization 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hi1
  have h53j : 1 ≤ 53 ^ k.factorization 53 := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hbound : 2 * (∏ r ∈ D, r) ≤ k := by
    rw [← hform]
    exact Nat.mul_le_mul (by simpa only [Nat.mul_one] using Nat.mul_le_mul h2i h53j) le_rfl
  have hDsmall : ∏ r ∈ D, r < 730087 := by clear * - hbound hlim; omega
  obtain ⟨c, hc⟩ := checked_cofactors D (Finset.mem_powerset.mpr hD) hDsmall
  have factor_exp_lt {r b : ℕ} (hr : r.Prime) (hb : 1460174 ≤ r ^ b) :
      k.factorization r < b := by
    by_contra! h
    have hdv := (hr.pow_dvd_iff_le_factorization hk0).mpr h
    exact (not_le_of_gt hlim) (hb.trans (Nat.le_of_dvd hkpos hdv))
  let i : Fin 21 := ⟨k.factorization 2, factor_exp_lt Nat.prime_two (by decide)⟩
  let j : Fin 4 := ⟨k.factorization 53, factor_exp_lt hz (by decide)⟩
  have hshape : 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c = k := by
    simpa only [i, j, hc] using hform
  have hpEq : p = 5779718143 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c) - 1 := by
    rw [hshape, ← hk, Nat.add_sub_cancel]
  have hlim' : 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c < 1460174 := by
    rw [hshape]
    exact hlim
  exact prime_successor_mem_smallSources i j c hi1 hlim' (hP p hp).1 hpEq

/-- A simple supplier of 5779718143 below the cutoff must be one of four listed values. -/
theorem supplier_5779718143_cases {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hq : 5779718143 ∈ P) (hp : p ∈ P) (hd : 5779718143 ∣ p + 1) :
    p ∈ ({739803922303, 78419215764223, 156826872092161, 2491613372574727} : Finset ℕ) ∨
      8439394159736881 ≤ p := by
  by_cases hlarge : 8439394159736881 ≤ p
  · exact Or.inr hlarge
  left
  have h176383 := mem_176383_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  exact small_supplier_cases hP E hm4
    (Finset.insert_subset h176383 (core_with_430783_subset hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573))
    (additional_prime_bound_after_forcing_176383 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573)
    hq hp hd (Nat.lt_of_not_ge hlarge)

private theorem not_dvd_even_power_add_one_5779718143 {a k : ℕ}
    (hq : Nat.Prime 5779718143) (hk : k % 2 = 0) : ¬ 5779718143 ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 5779718143) := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 5779718143).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod 5779718143) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod 5779718143 := (a : ZMod 5779718143) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hsq
  have hfull : u ^ 5779718142 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 2) ^ 2889859071 = 1 := by rw [← pow_mul]; exact hfull
  rw [hsq, (show Odd (2889859071 : ℕ) by decide).neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod 5779718143) = 0 := calc
    ((2 : ℕ) : ZMod 5779718143) = 1 + 1 := by norm_num
    _ = -1 + 1 := by rw [hhalf]
    _ = 0 := neg_add_cancel _
  exact (by decide : ¬ 5779718143 ∣ (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 5779718143).mp htwo)

/-- If 5779718143 occurs, it has exactly one simple supplier for even exponents. -/
theorem simple_supplier_of_5779718143 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : e % 2 = 0) (hq : 5779718143 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 5779718143 ∣ p + 1 := by
  have hqPrime := (hP _ hq).1
  exact Source53887.supply_of_balance hP E hq (by decide)
    (not_dvd_even_power_add_one_5779718143 hqPrime (by omega))
    (not_dvd_even_power_add_one_5779718143 hqPrime he2)

/-- The small supplier of 176383 itself has a unique simple supplier in the original integer. -/
theorem large_h2_supplier_of_5779718143 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n)
    (hq : 5779718143 ∈ n.primeFactors) :
    ∃! p : ℕ, p ∈ n.primeFactors ∧ ¬ p ^ 2 ∣ n ∧ 5779718143 ∣ p + 1 ∧
      (p ∈ ({739803922303, 78419215764223, 156826872092161, 2491613372574727} : Finset ℕ) ∨
        8439394159736881 ≤ p) := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 53)
  have prime_factor_of_mem {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have dvd_of_mem {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (prime_factor_of_mem hp)).2.1
  have mem_of_prime_factor {p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2)
      (hp53 : p ≠ 53) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, hp⟩, Finset.notMem_singleton.mpr hp53⟩
  have mem_of_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) :
      p ∈ P := mem_of_prime_factor (Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩) hp2 hp53
  have h127 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53With421.divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd (by norm_num) (by decide) (by decide) hd6781
  have h53887 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (large_h2_divisor_53887_of_mem_6781 h hS he h4 ha hd3391 hd6781)
  have hePos : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le hePos) (Nat.dvd_of_mod_eq_zero he)
  have he2 : n.factorization 53 % 2 = 0 := by clear * - he; omega
  have hqP := mem_of_prime_factor hq (by decide) (by decide)
  obtain ⟨p, ⟨hp, hd⟩, hunique⟩ := simple_supplier_of_5779718143 hP E h4 he2 hqP
  have hp53 : p ≠ 53 := fun heq => hzP (heq ▸ hp)
  refine ⟨p, ⟨prime_factor_of_mem hp, ?_, hd, ?_⟩, ?_⟩
  · intro hd2
    exact hp53 ((hS p).mp ⟨(hP p hp).1, (hP p hp).2, hd2⟩)
  · exact supplier_5779718143_cases hP hzP E h4 (Nat.succ_le_of_lt ha) he32
      h127 h421 h3391 h6781 h53887 (fun hr => hn107773 (dvd_of_mem hr))
      (fun hr => hn1048573 (dvd_of_mem hr)) hqP hp hd
  · rintro r ⟨hr, _, hrd, _⟩
    have hr2 : r ≠ 2 := fun hm => (by decide : ¬ 5779718143 ∣ 2 + 1) (hm ▸ hrd)
    have hr53 : r ≠ 53 := fun hm => (by decide : ¬ 5779718143 ∣ 53 + 1) (hm ▸ hrd)
    exact hunique r ⟨mem_of_prime_factor hr hr2 hr53, hrd⟩

end OMA.Erdos1052Z53With421.Branch6781
