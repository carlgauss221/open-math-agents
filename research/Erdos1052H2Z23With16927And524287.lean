import Erdos1052H2Z23With16927And194671

/-!
# Bounds in the branch with 16927, 194671 and 524287
-/

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23With16927And194671 (core supplier_8191_very_large)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z23Suppliers
  (has_supplier_of_mod_four_three supplier_524287_cases supplier_8461_next_cases
    supplier_733_without_775513 three_not_dvd_half_of_103)
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
  (odd_half_divisor)

/-- The compulsory simple primes in the branch that also contains 524287. -/
def extendedCore : Finset ℕ := insert 524287 core

/-- After 524287 occurs, all further simple primes are at least 1209286. -/
theorem additional_prime_bound {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : extendedCore ⊆ P) : ∀ p ∈ P, p ∉ extendedCore → 1209286 ≤ p := by
  have hnum : (2 : ℚ) ≤ (1 + 1 / (1209285 : ℚ)) *
      ∏ p ∈ extendedCore, (1 + 1 / (p : ℚ)) := by
    norm_num [extendedCore, core, doubleCore, largeCasePrimes,
      Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num : Nat.Prime 23) E hS hnum p hp hn)

/-- Several possible small suppliers are below the cutoff of the enlarged set. -/
theorem absent_small_primes {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : extendedCore ⊆ P) : ∀ p ∈ ({775513, 1048447, 1048573, 1083007, 1083391} : Finset ℕ),
      p ∉ P := by
  intro p hp hpP
  have hcut := additional_prime_bound hP E hS p hpP
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    exact (by decide : ¬ 1209286 ≤ _) (hcut (by decide))

/-- The simple supplier of 524287 is unique and is at least 16777183. -/
theorem unique_supplier_of_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hS : extendedCore ⊆ P) :
    ∃! p, p ∈ P ∧ 524287 ∣ p + 1 ∧ 16777183 ≤ p := by
  have hmEven : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨p, hp, hd⟩ := has_supplier_of_mod_four_three hP E hmEven he
    (hS (by decide : 524287 ∈ extendedCore)) (by decide)
  have hlarge : 16777183 ≤ p := (supplier_524287_cases hP E hm
      ((by decide : largeCasePrimes ⊆ extendedCore).trans hS) hp hd).resolve_left
    (fun hpEq => absent_small_primes hP E hS 1048573 (by decide) (hpEq ▸ hp))
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
    fun c hc hcdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hcdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  refine ⟨p, ⟨hp, hd, hlarge⟩, ?_⟩
  intro q hq
  exact F3 524287 (hP _ (hS (by decide : 524287 ∈ extendedCore))).1
    (by decide) (by decide) q hq.1 p hp hq.2.1 hd

/-- The same cutoff sharpens the lower bounds for three other simple suppliers. -/
theorem other_supplier_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hS : extendedCore ⊆ P) :
    ∀ p ∈ P,
      (733 ∣ p + 1 → 4315903 ≤ p) ∧ (8461 ∣ p + 1 → 3113647 ≤ p) ∧
      (8191 ∣ p + 1 → 122864999 ≤ p) := by
  have hB : largeCasePrimes ⊆ P := (by decide : largeCasePrimes ⊆ extendedCore).trans hS
  have hC : core ⊆ P := (Finset.subset_insert _ _).trans hS
  have hNo := absent_small_primes hP E hS
  intro p hp
  refine ⟨supplier_733_without_775513 hP E hm hB hp (hNo 775513 (by decide)), ?_, ?_⟩
  · intro hd
    rcases supplier_8461_next_cases hP E hm hB hp hd with rfl | rfl | hl
    · exact (by decide : ¬ 1209286 ≤ 16921)
        (additional_prime_bound hP E hS 16921 hp (by decide)) |>.elim
    · exact (hNo 1083007 (by decide) hp).elim
    · exact hl
  · intro hd
    exact (supplier_8191_very_large hP E hm hC hp hd).resolve_left
      (fun hpEq => hNo 1048447 (by decide) (hpEq ▸ hp))

/-- A factor congruent to 2 modulo 3, coprime to 2, 5 and 23, is impossible
in the factorization of the corresponding power of 4 plus one. -/
private theorem modular_factor_forbids_index {m e d a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (ha : a ∣ 4 ^ d + 1) (ha3 : a % 3 = 2)
    (ha2 : ¬ 2 ∣ a) (ha5 : ¬ 5 ∣ a) (ha23 : ¬ 23 ∣ a) : ¬ d ∣ m / 2 := by
  intro hd
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
    fun c hc hce => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hce))
  obtain ⟨_, F2, _, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, _, h3src⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm
  have hp3 : ∀ p ∈ a.primeFactorsList, p % 3 = 1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hpa := Nat.dvd_of_mem_primeFactorsList hp
    have hp2 : p ≠ 2 := fun h => ha2 (h ▸ hpa)
    have hp23 : p ∉ ({23} : Finset ℕ) := fun h => ha23 (Finset.mem_singleton.mp h ▸ hpa)
    have hpP := F2 p hprime hp2 hp23 (hpa.trans (ha.trans (odd_half_divisor hm hd)))
    have hne0 : p % 3 ≠ 0 := by
      intro h
      have hz := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hpa)
      omega
    have hne2 : p % 3 ≠ 2 := by
      intro h
      have h3p : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact ha5 ((h3src p hpP h3p) ▸ hpa)
    omega
  have mod_prod (L : List ℕ) (hL : ∀ p ∈ L, p % 3 = 1) : L.prod % 3 = 1 := by
    induction L with
    | nil => decide
    | cons p L ih =>
      have hp := hL p (List.mem_cons_self ..)
      have htail := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
      rw [List.prod_cons, Nat.mul_mod, hp, htail]
  have h := mod_prod a.primeFactorsList hp3
  rw [Nat.prod_primeFactorsList (by omega : a ≠ 0)] at h
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
set_option exponentiation.threshold 320 in
/-- Every prime factor of the half-exponent is at least 271. -/
theorem prime_index_ge_271 {m e d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hS : extendedCore ⊆ P) (hdp : d.Prime) (hdm : d ∣ m / 2) :
    271 ≤ d := by
  by_contra! hsmall
  suffices h : ¬ d ∣ m / 2 by exact h hdm
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
    fun c hc hce => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hce))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound hP E hS
  have root_mem (i p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp23 : p ∉ ({23} : Finset ℕ))
      (hdpp : p ∣ 4 ^ i + 1) (hdi : i ∣ m / 2) : p ∈ P :=
    F2 p hp hp2 hp23 (hdpp.trans (odd_half_divisor hm hdi))
  have forbid (i p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp23 : p ∉ ({23} : Finset ℕ))
      (hdpp : p ∣ 4 ^ i + 1) (hout : p ∉ extendedCore) (hlt : p < 1209286) :
      ¬ i ∣ m / 2 :=
    fun hdi => (not_lt_of_ge (hcut p (root_mem i p hp hp2 hp23 hdpp hdi) hout)) hlt
  have forbid_next (i p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp23 : p ∉ ({23} : Finset ℕ))
      (hdpp : p ∣ 4 ^ i + 1) (hq : q.Prime) (hq2 : q ≠ 2) (hq23 : q ∉ ({23} : Finset ℕ))
      (hdq : q ∣ p + 1) (hout : q ∉ extendedCore) (hlt : q < 1209286) :
      ¬ i ∣ m / 2 := by
    intro hdi
    have hqP := F1 q hq hq2 hq23 p (root_mem i p hp hp2 hp23 hdpp hdi) hdq
    exact (not_lt_of_ge (hcut q hqP hout)) hlt
  have cover : ∀ j : Fin 271, (j : ℕ).Prime →
      (j : ℕ) ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
        103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
        173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
        241, 251, 257, 263, 269} : Finset ℕ) := by decide
  have hs := cover ⟨d, hsmall⟩ hdp
  change d ∈ _ at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  -- These modular witnesses use exact divisibility, including the factors for 151 and 239.
  -- https://factordb.com/index.php?id=1000000000012150326
  -- https://factordb.com/index.php?id=1000000000012150502
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · rintro ⟨k, hk⟩
    omega
  · exact three_not_dvd_half_of_103 hP E hm (hS (by decide : 103 ∈ extendedCore))
  · exact forbid 5 41 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 7 29 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 11 397 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 13 53 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 17 137 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 19 229 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 23 277 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 29 107367629 8501 (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 31 5581 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 37 149 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 41 10169 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 43 173 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 47 3761 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp := root_mem 53 15358129 (by norm_num) (by decide) (by decide) (by decide) hd
    have hq := F1 1535813 (by norm_num) (by decide) (by decide) 15358129 hp (by decide)
    have hr := F1 17 (by norm_num) (by decide) (by decide) 1535813 hq (by decide)
    exact (by decide : ¬ 1209286 ≤ 17) (hcut _ hr (by decide))
  · exact forbid 59 1181 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 61 1709 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 67 269 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 71 569 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 73 293 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 79 317 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 83 997 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 89 1069 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 97 389 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 101 809 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 103 41201 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 107 857 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 109 5669 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 113 58309 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 127 509 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 131 642811237 10937 (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 137 189061 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 139 557 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 149 1789 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm (a := 130530323901899210670077)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 157 2790467761 1493 (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 163 653 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 167 75005713 232937 (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm (a := 13625405957)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm (a := 31815461)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 181 9413 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 191 3821 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 193 773 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 197 4729 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 199 797 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm (a := 95110361)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 223 11597 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 227 5449 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 229 2749 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 233 30757 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm (a := 77852679293)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm (a := 15594629)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 251 5021 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm (a := 360197837)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 263 119929 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 269 2153 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The exponent of 2 is at least 542 when 16927, 194671 and 524287 occur. -/
theorem exponent_ge_542 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hS : extendedCore ⊆ P) : 542 ≤ m := by
  have h46 := OMA.Erdos1052Z23With16927And194671.exponent_ge_46 hP E hm
    ((by decide : core ⊆ extendedCore).trans hS)
  have hne1 : m / 2 ≠ 1 := by omega
  have hpos : 0 < m / 2 := by omega
  have hmin := prime_index_ge_271 hP E hm hS
    (Nat.minFac_prime hne1) (Nat.minFac_dvd (m / 2))
  have hle := Nat.minFac_le hpos
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem large_h2_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16927 : 16927 ∣ n) (h194671 : 194671 ∣ n)
    (h524287 : 524287 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ padicValNat 2 n + 1) * (1 + 23 ^ n.factorization 23) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 23 ^ n.factorization 23 * ∏ p ∈ P, p) ∧
      extendedCore ⊆ P := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hp23 : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun ht => hp23 (Finset.mem_singleton.mp ht)⟩
  have h103 := (OMA.Erdos1052Z23.h2_z23_large_requires_103 h hS he h4 ha).1
  obtain ⟨h733, h367⟩ := OMA.Erdos1052Z23No733.divisors_of_large_h2 h hS he h4 ha
  have h823 := OMA.Erdos1052Z23Requires823.divisor_823_of_large_h2 h hS he h4 ha
  have h4231 := OMA.Erdos1052Z23Requires4231.divisor_4231_of_large_h2 h hS he h4 ha
  have h103P := memP 103 (by norm_num) (by decide) (by decide) h103
  have h823P := memP 823 (by norm_num) (by decide) (by decide) h823
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ n.factorization 23 → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨h3P, h5P, _, _⟩ := setup5 hP hz (by decide) E h4
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13P := F1 13 (by decide) (by decide) (by decide) 103 h103P (by decide)
  have h7P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hCore : largeCasePrimes ⊆ P := by
    intro r hr
    simp only [largeCasePrimes, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3P
    · exact h5P
    · exact h7P
    · exact h13P
    · exact h103P
    · exact memP 367 (by norm_num) (by decide) (by decide) h367
    · exact memP 733 (by norm_num) (by decide) (by decide) h733
    · exact h823P
    · exact memP 4231 (by norm_num) (by decide) (by decide) h4231
  obtain ⟨h8191, h8461⟩ := OMA.Erdos1052Z23SingleExtensions.both_extensions_divide_of_large_h2 h hS he h4 ha
  refine ⟨hP, E, ?_⟩
  exact Finset.insert_subset (memP 524287 (by norm_num) (by decide) (by decide) h524287)
    (Finset.insert_subset (memP 194671 (by norm_num) (by decide) (by decide) h194671)
      (Finset.insert_subset (memP 16927 (by norm_num) (by decide) (by decide) h16927)
        (Finset.insert_subset (memP 8191 (by norm_num) (by decide) (by decide) h8191)
          (Finset.insert_subset (memP 8461 (by norm_num) (by decide) (by decide) h8461) hCore))))

/-- Direct form of the lower bound for a large solution in this branch. -/
theorem large_h2_exponent_ge_542 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16927 : 16927 ∣ n) (h194671 : 194671 ∣ n)
    (h524287 : 524287 ∣ n) : 542 ≤ padicValNat 2 n := by
  obtain ⟨hP, E, hC⟩ := large_h2_balance h hS he h4 ha h16927 h194671 h524287
  exact exponent_ge_542 hP E h4 hC

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (far_step table_close kk_le)
open OMA.Erdos1052Z23Suppliers (next_supplier_lower_bounds)
open OMA.Erdos1052Z23BothExtensions
  (mersenneExceptions leafExceptions leafTailThroughFive mersenne_product_sharp zleaf_product_through_five)

private inductive SupplierProfile
  | original
  | largeMinimum
  | higherMinimum
  | largestMinimum

private def SupplierProfile.cutoff (profile : SupplierProfile) (c : ℕ) : ℕ :=
  match profile with
  | .original => 20000000
  | .largeMinimum =>
      if c = 8461 then 17328127 else if c = 194671 then 24917887 else
      if c = 524287 then 16777183 else 33000000
  | .higherMinimum =>
      if c = 8461 then 17328127 else
      if c = 524287 then 16777183 else 24816445
  | .largestMinimum =>
      if c = 733 then 33000000 else if c = 8461 then 17328127 else
      if c = 194671 then 24917887 else if c = 524287 then 16777183 else 33000000

private def supplierFactor (profile : SupplierProfile) (c : ℕ) : ℚ :=
  ((profile.cutoff c : ℕ) + 1 : ℚ) / ((profile.cutoff c : ℕ) - 1 : ℚ)

private def w12408223 (profile : SupplierProfile) : ℚ :=
  match profile with
  | .higherMinimum | .largestMinimum => (12408224 / 12408223) * (74449338 / 74449336)
  | _ => 12408224 / 12408222

private def w733 (profile : SupplierProfile) : ℚ := (734 / 733) *
  match profile with
  | .higherMinimum | .largestMinimum => w12408223 profile
  | _ => supplierFactor profile 733
private def w823 (profile : SupplierProfile) : ℚ := (824 / 823) * supplierFactor profile 823
private def w103 (profile : SupplierProfile) : ℚ := (104 / 103) * w823 profile
private def w13 (profile : SupplierProfile) : ℚ := (14 / 13) * w103 profile
private def w7 (profile : SupplierProfile) : ℚ := (8 / 7) * w13 profile
private def w367 (profile : SupplierProfile) : ℚ := (368 / 367) * w733 profile
private def w8951737 (profile : SupplierProfile) : ℚ :=
  match profile with
  | .largestMinimum => (8951738 / 8951737) * (322262532 / 322262530)
  | _ => 8951738 / 8951736

private def w8461 (profile : SupplierProfile) : ℚ := (8462 / 8461) *
  match profile with
  | .largestMinimum => w8951737 profile
  | _ => supplierFactor profile 8461
private def w4231 (profile : SupplierProfile) : ℚ := (4232 / 4231) * w8461 profile
private def w8191 : ℚ := (8192 / 8191) * (122865000 / 122864998)
private def w16927 : ℚ := (16928 / 16927) * (71635064 / 71635062)
private def w194671 (profile : SupplierProfile) : ℚ := (194672 / 194671) * supplierFactor profile 194671
private def w524287 (profile : SupplierProfile) : ℚ := (524288 / 524287) * supplierFactor profile 524287

private def capExcluded : Finset ℕ := {31, 127, 1471, 94207, 131071, 1083391}

private def boundedWeight (profile : SupplierProfile) (p : ℕ) : ℚ :=
  if p ∈ capExcluded then 1 else
    if p = 3 then (8 / 5) else
    if p = 5 then (6 / 5) else
    if p = 7 then w7 profile else
    if p = 13 then w13 profile else
    if p = 103 then w103 profile else
    if p = 367 then w367 profile else
    if p = 733 then w733 profile else
    if p = 823 then w823 profile else
    if p = 4231 then w4231 profile else
    if p = 8191 then w8191 else
    if p = 8461 then w8461 profile else
    if p = 16927 then w16927 else
    if p = 194671 then w194671 profile else
    if p = 524287 then w524287 profile else
    if p = 12408223 then w12408223 profile else
    if p = 8951737 then w8951737 profile else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem bounded_weight_bounds (profile : SupplierProfile) {p : ℕ} (hp : 2 ≤ p) (hn : p ∉ capExcluded) :
    1 + 1 / (p : ℚ) ≤ boundedWeight profile p ∧
      boundedWeight profile p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h5 : p = 5
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h7 : p = 7
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h13 : p = 13
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h103 : p = 103
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h367 : p = 367
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h733 : p = 733
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h823 : p = 823
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h4231 : p = 4231
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h8191 : p = 8191
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h8461 : p = 8461
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h16927 : p = 16927
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h194671 : p = 194671
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h524287 : p = 524287
  · subst p
    cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  by_cases h12408223 : p = 12408223
  · subst p
    cases profile <;> norm_num [boundedWeight, capExcluded, w12408223]
  by_cases h8951737 : p = 8951737
  · subst p
    cases profile <;> norm_num [boundedWeight, capExcluded, w8951737]
  simp only [boundedWeight, if_neg hn, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103, if_neg h367, if_neg h733, if_neg h823, if_neg h4231, if_neg h8191, if_neg h8461, if_neg h16927, if_neg h194671, if_neg h524287, if_neg h12408223, if_neg h8951737]
  exact ⟨one_add_le_B hp, le_rfl⟩

private def mersenneCap (profile : SupplierProfile) : ℚ :=
  (∏ p ∈ mersenneExceptions, boundedWeight profile p) * (536870912 / 536870911)

private def leafCap (profile : SupplierProfile) : ℚ := (∏ p ∈ leafExceptions, boundedWeight profile p) * leafTailThroughFive

private theorem cap_certificate (profile : SupplierProfile) :
    (1 + 1 / (2 : ℚ) ^ 46) * (((1 + 23 ^ 32 : ℕ) : ℚ) / ((23 ^ 32 : ℕ) : ℚ)) *
      (mersenneCap profile * leafCap profile) < 2 := by
  cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, mersenneCap, leafCap, mersenneExceptions, leafExceptions,
    Finset.prod_insert, Finset.prod_singleton, leafTailThroughFive, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]

private def supplierTargets : Finset ℕ := {733, 823, 8461, 194671, 524287}

set_option maxHeartbeats 2500000 in
private theorem source_of_12408223_is_far {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) {p : ℕ} (hp : p ∈ P)
    (hd : 12408223 ∣ p + 1) : 74449337 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  have hp2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear hP hp hlt hk
    omega
  have hk2 : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ hp2)).resolve_left (by decide)
  have hkCases : k = 2 ∨ k = 4 := by
    clear hP hp hp2
    omega
  rcases hkCases with rfl | rfl
  · have heq : p = 24816445 := Nat.succ.inj (show p + 1 = 24816445 + 1 from hk)
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 24816445) (by decide) (by decide))
      (heq ▸ (hP p hp).1)
  · have heq : p = 49632891 := Nat.succ.inj (show p + 1 = 49632891 + 1 from hk)
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 49632891) (by decide) (by decide))
      (heq ▸ (hP p hp).1)

private def exceptionalSupplier (profile : SupplierProfile) (c p : ℕ) : Prop :=
  ((profile = .higherMinimum ∨ profile = .largestMinimum) ∧ c = 733 ∧ p = 12408223) ∨
    (profile = .largestMinimum ∧ c = 8461 ∧ p = 8951737)

private theorem exceptional_supplier_target {profile : SupplierProfile} {c p : ℕ}
    (hex : exceptionalSupplier profile c p) : c = 733 ∨ c = 8461 :=
  hex.elim (fun h => Or.inl h.2.1) (fun h => Or.inr h.2.1)

set_option maxHeartbeats 2500000 in
private theorem source_of_8951737_is_far {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) {p : ℕ} (hp : p ∈ P)
    (hd : 8951737 ∣ p + 1) : 322262531 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  have hp2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear hP hp hlt hk
    omega
  obtain ⟨j, hj⟩ := (Nat.prime_two.dvd_mul.mp (hk ▸ hp2)).resolve_left (by decide)
  have hpj : p + 1 = 17903474 * j := by rw [hk, hj, ← Nat.mul_assoc]
  have hjlt : j < 18 := by
    clear * - hpj hlt
    by_contra! hj
    have hmul := Nat.mul_le_mul_left 17903474 hj
    omega
  have hjpos : 0 < j := by
    clear * - hpj
    by_contra! hj
    simp [Nat.eq_zero_of_le_zero hj] at hpj
  let divs : Fin 18 → ℕ := ![0, 7, 3, 37, 5, 3, 29, 43, 3, 5, 13, 3, 31, 11, 3, 7, 4349, 3]
  have htab : ∀ j : Fin 18, 0 < (j : ℕ) →
      1 < divs j ∧ divs j < 17903474 * (j : ℕ) - 1 ∧
        divs j ∣ 17903474 * (j : ℕ) - 1 := by decide
  obtain ⟨hd1, hdlt, hdiv⟩ := htab ⟨j, hjlt⟩ hjpos
  change divs ⟨j, hjlt⟩ < 17903474 * j - 1 at hdlt
  change divs ⟨j, hjlt⟩ ∣ 17903474 * j - 1 at hdiv
  rw [← hpj, Nat.add_sub_cancel] at hdlt hdiv
  exact (Nat.not_prime_of_dvd_of_lt hdiv hd1 hdlt) (hP p hp).1

set_option maxHeartbeats 10000000 in
private theorem contradiction_from_supplier_cutoffs {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hC : extendedCore ⊆ P) (profile : SupplierProfile)
    (hEx : ∀ p ∈ P, p ∉ capExcluded)
    (source_ge : ∀ c p, c ∈ supplierTargets → p ∈ P → c ∣ p + 1 →
      profile.cutoff c ≤ p ∨ exceptionalSupplier profile c p) : False := by
  classical
  have hS : largeCasePrimes ⊆ P := (by decide : largeCasePrimes ⊆ extendedCore).trans hC
  have hm46 := OMA.Erdos1052Z23With16927And194671.exponent_ge_46 hP E hm
    ((by decide : core ⊆ extendedCore).trans hC)
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ boundedWeight profile p ∧
      boundedWeight profile p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => bounded_weight_bounds profile (hP p hp).1.two_le (hEx p hp)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      boundedWeight profile c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * boundedWeight profile p ≤ boundedWeight profile c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by norm_num) (by decide) (by decide) p hp 13 (hC (by decide)) hd (by decide)]
      cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 103 (hC (by decide)) hd (by decide)]
      cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
    by_cases h103 : c = 103
    · subst c
      rw [F3 103 (by norm_num) (by decide) (by decide) p hp 823 (hC (by decide)) hd (by decide)]
      cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
    by_cases h367 : c = 367
    · subst c
      rw [F3 367 (by norm_num) (by decide) (by decide) p hp 733 (hC (by decide)) hd (by decide)]
      cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
    by_cases h733 : c = 733
    · subst c
      rcases source_ge 733 p (by decide) hp hd with hfar | hex
      · exact far_step (c := 733) (N := profile.cutoff 733) (by cases profile <;> decide)
          hfar hwp (by cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287])
      · obtain ⟨hprofile, _, rfl⟩ : (profile = .higherMinimum ∨ profile = .largestMinimum) ∧
            733 = 733 ∧ p = 12408223 :=
          hex.resolve_right (fun h => (by decide : 733 ≠ 8461) h.2.1)
        rcases hprofile with rfl | rfl <;> norm_num [boundedWeight, capExcluded, w733, w12408223]
    by_cases h823 : c = 823
    · subst c
      exact far_step (c := 823) (N := profile.cutoff 823) (by cases profile <;> decide)
        ((source_ge 823 p (by decide) hp hd).resolve_right (fun h => (by decide : ¬ (823 = 733 ∨ 823 = 8461)) (exceptional_supplier_target h))) hwp (by cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287])
    by_cases h4231 : c = 4231
    · subst c
      rw [F3 4231 (by norm_num) (by decide) (by decide) p hp 8461 (hC (by decide)) hd (by decide)]
      cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
    by_cases h8191 : c = 8191
    · subst c
      have hfar := (other_supplier_bounds hP E hm hC p hp).2.2 hd
      exact far_step (c := 8191) (N := 122864999) (by decide) hfar hwp (by cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287])
    by_cases h8461 : c = 8461
    · subst c
      rcases source_ge 8461 p (by decide) hp hd with hfar | hex
      · exact far_step (c := 8461) (N := profile.cutoff 8461)
          (by cases profile <;> decide) hfar hwp
          (by cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737,
            boundedWeight, capExcluded, w8461])
      · obtain ⟨rfl, _, rfl⟩ : profile = .largestMinimum ∧ 8461 = 8461 ∧ p = 8951737 :=
          hex.resolve_left (fun h => (by decide : 8461 ≠ 733) h.2.1)
        norm_num [boundedWeight, capExcluded, w8461, w8951737]
    by_cases h16927 : c = 16927
    · subst c
      have hfar := next_supplier_lower_bounds hP E hm hS hp (Or.inr rfl) hd
      exact far_step (c := 16927) (N := 71635063) (by decide) (by simpa using hfar) hwp (by cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287])
    by_cases h194671 : c = 194671
    · subst c
      exact far_step (c := 194671) (N := profile.cutoff 194671) (by cases profile <;> decide)
        ((source_ge 194671 p (by decide) hp hd).resolve_right (fun h => (by decide : ¬ (194671 = 733 ∨ 194671 = 8461)) (exceptional_supplier_target h))) hwp (by cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287])
    by_cases h524287 : c = 524287
    · subst c
      exact far_step (c := 524287) (N := profile.cutoff 524287) (by cases profile <;> decide)
        ((source_ge 524287 p (by decide) hp hd).resolve_right (fun h => (by decide : ¬ (524287 = 733 ∨ 524287 = 8461)) (exceptional_supplier_target h))) hwp (by cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287])
    by_cases h12408223 : c = 12408223
    · subst c
      cases profile with
      | original => exact (hne (by norm_num [boundedWeight, capExcluded, w12408223])).elim
      | largeMinimum => exact (hne (by norm_num [boundedWeight, capExcluded, w12408223])).elim
      | higherMinimum | largestMinimum =>
        exact far_step (c := 12408223) (N := 74449337) (by decide)
          (source_of_12408223_is_far hP hp hd) hwp
          (by norm_num [boundedWeight, capExcluded, w12408223])
    by_cases h8951737 : c = 8951737
    · subst c
      cases profile with
      | original | largeMinimum | higherMinimum =>
        exact (hne (by norm_num [boundedWeight, capExcluded, w8951737])).elim
      | largestMinimum =>
        exact far_step (c := 8951737) (N := 322262531) (by decide)
          (source_of_8951737_is_far hP hp hd) hwp
          (by norm_num [boundedWeight, capExcluded, w8951737])
    exact (hne (by simp [boundedWeight, hEx c hc, h3, h5, h7, h13, h103, h367, h733, h823, h4231, h8191, h8461, h16927, h194671, h524287, h12408223, h8951737])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (boundedWeight profile) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ boundedWeight profile x ∧
      boundedWeight profile x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    have hk : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨(le_add_of_nonneg_right hk).trans h1, h2⟩
  have hMD : ∀ x ∈ mersenneExceptions, 1 ≤ boundedWeight profile x := by
    intro x hx
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  have hZD : ∀ x ∈ leafExceptions, 1 ≤ boundedWeight profile x := by
    intro x hx
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases profile <;> norm_num [supplierFactor, SupplierProfile.cutoff, w12408223, w8951737, boundedWeight, capExcluded, w733, w823, w103, w13, w7, w367, w8461, w4231, w8191, w16927, w194671, w524287]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), boundedWeight profile x ≤ mersenneCap profile := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hxL, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hMD
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), boundedWeight profile x ≤ leafCap profile := by
    apply zleaf_product_through_five
    · intro x hx
      exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact ⟨hxz, hf x hxL⟩
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hZD
  have hM0 : 0 ≤ mersenneCap profile :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hMD x hx)) (by norm_num)
  have hZ0 : 0 ≤ leafCap profile :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hZD x hx)) (by norm_num [leafTailThroughFive])
  have hX : ∏ x ∈ L, boundedWeight profile x ≤ mersenneCap profile * leafCap profile := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  exact table_close (C := mersenneCap profile) (Z := leafCap profile) hm46
    (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he) hM0 hZ0 (le_refl _) (cap_certificate profile)

set_option maxHeartbeats 2600000 in
/-- An additional simple prime lies below twenty million in this branch. -/
theorem exists_additional_prime_below_20000000 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hC : extendedCore ⊆ P) :
    ∃ p ∈ P, p ∉ extendedCore ∧ p < 20000000 := by
  classical
  by_contra! hn
  have hEx : ∀ p ∈ P, p ∉ capExcluded := by
    intro p hp hx
    have hOut := Finset.disjoint_left.mp (by decide : Disjoint capExcluded extendedCore) hx
    have hlim : ∀ q ∈ capExcluded, q < 20000000 := by decide
    exact (not_lt_of_ge (hn p hp hOut)) (hlim p hx)
  have source_ge (c p : ℕ) (hc : c ∈ supplierTargets) (hp : p ∈ P)
      (hd : c ∣ p + 1) : 20000000 ≤ p := by
    apply hn p hp
    intro hx
    have htab : ∀ q ∈ supplierTargets, ∀ r ∈ extendedCore, ¬ q ∣ r + 1 := by decide
    exact htab c hc p hx hd
  exact contradiction_from_supplier_cutoffs hP E hm he hC .original hEx (fun c p hc hp hd => Or.inl (source_ge c p hc hp hd))

/-- In the original formulation, an additional prime divisor lies in the verified interval. -/
theorem additional_prime_interval_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16927 : 16927 ∣ n) (h194671 : 194671 ∣ n)
    (h524287 : 524287 ∣ n) :
    ∃ p, p.Prime ∧ p ∣ n ∧ 1209286 ≤ p ∧ p < 20000000 := by
  obtain ⟨hP, E, hC⟩ := large_h2_balance h hS he h4 ha h16927 h194671 h524287
  have hz : Nat.Prime 23 := by norm_num
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 23 := by omega
  obtain ⟨p, hp, hOut, hlt⟩ := exists_additional_prime_below_20000000 hP E h4 he32 hC
  refine ⟨p, (hP p hp).1, ?_, additional_prime_bound hP E hC p hp hOut, hlt⟩
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_primeFactors_pow_self)

def additionalPrimeCandidates : Finset ℕ :=
  {1685503, 3113647, 4315903, 4826071, 4845823, 6229471, 8951737, 12408223, 16777183, 17328127}

def successorForm (i j a b c d e : ℕ) : ℕ :=
  2 ^ i * 23 ^ j * 733 ^ a * 823 ^ b * 8461 ^ c * 194671 ^ d * 524287 ^ e

private def compositeDivisors : List ℕ := [2, 3, 5, 7, 11, 17, 19, 31, 47, 103, 269, 761, 1103]

private def candidateChecked (x : ℕ) : Bool :=
  if x < 1209286 then true else if x < 20000000 then
    decide (x ∈ additionalPrimeCandidates) ||
      compositeDivisors.any (fun d => decide (d < x ∧ d ∣ x))
  else true

private def allPositions (n : ℕ) (test : ℕ → Bool) : Bool :=
  (List.range n).all test

private def checkRow (i : ℕ) : Bool :=
  allPositions 6 fun j =>
    allPositions 2 fun a =>
      allPositions 2 fun b =>
        allPositions 2 fun c =>
          allPositions 2 fun d =>
            allPositions 2 fun e =>
              candidateChecked (successorForm i j a b c d e - 1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem rows_checked (i : Fin 25) : checkRow i = true := by
  fin_cases i <;> decide

private theorem candidate_check
    (i : Fin 25) (j : Fin 6) (a b c d e : Fin 2) :
    candidateChecked (successorForm i j a b c d e - 1) = true := by
  have h := rows_checked i
  simp only [checkRow, allPositions, List.all_eq_true, List.mem_range] at h
  exact h j j.isLt a a.isLt b b.isLt c c.isLt d d.isLt e e.isLt

private theorem candidate_table :
    ∀ (i : Fin 25) (j : Fin 6) (a b c d e : Fin 2),
      let x := successorForm i j a b c d e - 1
      1209286 ≤ x → x < 20000000 → x.Prime → x ∈ additionalPrimeCandidates := by
  intro i j a b c d e x hlo hhi hx
  have hb : candidateChecked x = true := candidate_check i j a b c d e
  have h : x ∈ additionalPrimeCandidates ∨
      ∃ d ∈ compositeDivisors, d < x ∧ d ∣ x := by
    simpa [candidateChecked, not_lt_of_ge hlo, hhi, Bool.or_eq_true, List.any_eq_true] using hb
  rcases h with h | ⟨d, hd, hlt, hdvd⟩
  · exact h
  · have hsmall : ∀ k ∈ compositeDivisors, 1 < k := by decide
    exact (Nat.not_prime_of_dvd_of_lt hdvd (hsmall d hd) hlt hx).elim

set_option maxHeartbeats 1500000 in
private theorem restricted_successor {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hS : extendedCore ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hlow : 1209286 ≤ p) (hhigh : p < 33000000)
    (hsmall : ∀ q ∈ P, q < p → 2 * q ≤ p + 1 → q ∣ p + 1 → q ∈ extendedCore) :
    ∃ (i : Fin 25) (j : Fin 6) (a b c d f : Fin 2),
      successorForm i j a b c d f = p + 1 := by
  classical
  have hp1 : p + 1 ≠ 0 := by omega
  have hpodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have h2p : 2 ∣ p + 1 := by omega
  have hK : ∀ q : ℕ, q.Prime → q ∣ 23 ^ e → q ∈ ({23} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm
  have hB : largeCasePrimes ⊆ P := (by decide : largeCasePrimes ⊆ extendedCore).trans hS
  let S : Finset ℕ := {2, 23, 733, 823, 8461, 194671, 524287}
  have hsupport : (p + 1).primeFactors ⊆ S := by
    intro q hqF
    obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hqF
    by_cases hq2 : q = 2
    · subst q
      decide
    by_cases hq23 : q = 23
    · subst q
      decide
    have hqP := F1 q hq hq2 (Finset.notMem_singleton.mpr hq23) p hp hd
    have hqle : q < p ∧ 2 * q ≤ p + 1 := by
      obtain ⟨k, hk⟩ := hd
      have hn2 : ¬ 2 ∣ q := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
      have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ h2p)).resolve_left hn2
      have hkpos : 0 < k := by
        by_contra! hn
        simp [Nat.eq_zero_of_le_zero hn] at hk
      have hmul := Nat.mul_le_mul_left q (Nat.le_of_dvd hkpos hkEven)
      have hq2le := hq.two_le
      omega
    have hqC : q ∈ extendedCore := hsmall q hqP hqle.1 hqle.2 hd
    simp only [extendedCore, core, doubleCore, largeCasePrimes, Finset.mem_insert,
      Finset.mem_singleton] at hqC
    rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · have hfar := next_supplier_lower_bounds hP E hm hB hp (Or.inr rfl) hd
      exact ((not_lt_of_ge (show 71635063 ≤ p by simpa using hfar))
        (hhigh.trans (by decide))).elim
    · exact ((not_lt_of_ge ((other_supplier_bounds hP E hm hS p hp).2.2 hd))
        (hhigh.trans (by decide))).elim
    · decide
    · have heq := h3src p hp hd
      exact ((by decide : ¬ 1209286 ≤ 5) (heq ▸ hlow)).elim
    · exact (h5no p hp hd).elim
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 (hS (by decide)) hd (by decide)
      exact ((by decide : ¬ 1209286 ≤ 13) (heq ▸ hlow)).elim
    · have heq := F3 13 (by decide) (by decide) (by decide) p hp 103 (hS (by decide)) hd (by decide)
      exact ((by decide : ¬ 1209286 ≤ 103) (heq ▸ hlow)).elim
    · have heq := F3 103 (by norm_num) (by decide) (by decide) p hp 823 (hS (by decide)) hd (by decide)
      exact ((by decide : ¬ 1209286 ≤ 823) (heq ▸ hlow)).elim
    · have heq := F3 367 (by norm_num) (by decide) (by decide) p hp 733 (hS (by decide)) hd (by decide)
      exact ((by decide : ¬ 1209286 ≤ 733) (heq ▸ hlow)).elim
    · decide
    · decide
    · have heq := F3 4231 (by norm_num) (by decide) (by decide) p hp 8461 (hS (by decide)) hd (by decide)
      exact ((by decide : ¬ 1209286 ≤ 8461) (heq ▸ hlow)).elim
  have hprod : ∏ q ∈ S, q ^ (p + 1).factorization q = p + 1 := by
    rw [← Finset.prod_subset hsupport]
    · exact prod_primeFactors_pow_self hp1
    · intro q _ hq
      have heq : (p + 1).factorization q = 0 := by
        have hmem : q ∉ (p + 1).factorization.support := by simpa using hq
        exact Finsupp.notMem_support_iff.mp hmem
      rw [heq, pow_zero]
  have exp_lt {q b : ℕ} (hq : q.Prime) (hb : 33000000 < q ^ b) :
      (p + 1).factorization q < b := by
    by_contra! hn
    have hd := (hq.pow_dvd_iff_le_factorization hp1).mpr hn
    have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have exp_lt_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq23 : q ≠ 23) :
      (p + 1).factorization q < 2 := by
    by_contra! hn
    have hd := (hq.pow_dvd_iff_le_factorization hp1).mpr hn
    exact F6 q hq hq2 (Finset.notMem_singleton.mpr hq23) p hp (by simpa [pow_two] using hd)
  let i : Fin 25 := ⟨(p + 1).factorization 2, exp_lt Nat.prime_two (by decide)⟩
  let j : Fin 6 := ⟨(p + 1).factorization 23, exp_lt (by norm_num) (by decide)⟩
  let a : Fin 2 := ⟨(p + 1).factorization 733, exp_lt_two (by norm_num) (by decide) (by decide)⟩
  let b : Fin 2 := ⟨(p + 1).factorization 823, exp_lt_two (by norm_num) (by decide) (by decide)⟩
  let c : Fin 2 := ⟨(p + 1).factorization 8461, exp_lt_two (by norm_num) (by decide) (by decide)⟩
  let d : Fin 2 := ⟨(p + 1).factorization 194671, exp_lt_two (by norm_num) (by decide) (by decide)⟩
  let f : Fin 2 := ⟨(p + 1).factorization 524287, exp_lt_two (by norm_num) (by decide) (by decide)⟩
  have hform : successorForm i j a b c d f = p + 1 := by
    simpa [successorForm, i, j, a, b, c, d, f, Nat.mul_assoc, S, Finset.prod_insert,
      Finset.prod_singleton] using hprod
  exact ⟨i, j, a, b, c, d, f, hform⟩

set_option maxHeartbeats 1500000 in
/-- The successor of the least additional simple prime has a restricted factorization. -/
theorem least_additional_prime_successor {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hS : extendedCore ⊆ P) :
    ∃ p ∈ P, p ∉ extendedCore ∧ 1209286 ≤ p ∧ p < 20000000 ∧
      (∀ q ∈ P, q ∉ extendedCore → p ≤ q) ∧
      ∃ (i : Fin 25) (j : Fin 6) (a b c d f : Fin 2),
        successorForm i j a b c d f = p + 1 := by
  classical
  obtain ⟨x, hx, hxout, hxlt⟩ := exists_additional_prime_below_20000000 hP E hm he hS
  let R := P.filter (fun p => p ∉ extendedCore)
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx, hxout⟩
  let p := R.min' ⟨x, hxR⟩
  obtain ⟨hp, hpout⟩ := Finset.mem_filter.mp (Finset.min'_mem R ⟨x, hxR⟩)
  have hlow := additional_prime_bound hP E hS p hp hpout
  have hhigh : p < 20000000 := lt_of_le_of_lt (Finset.min'_le R x hxR) hxlt
  refine ⟨p, hp, hpout, hlow, hhigh, ?_, ?_⟩
  · intro q hq hqOut
    exact Finset.min'_le R q (Finset.mem_filter.mpr ⟨hq, hqOut⟩)
  · apply restricted_successor hP E hm hS hp hlow (hhigh.trans (by decide))
    intro q hq hqlt _ _
    by_contra hOut
    have hle := Finset.min'_le R q (Finset.mem_filter.mpr ⟨hq, hOut⟩)
    exact (not_lt_of_ge hle) hqlt

/-- The least additional simple prime lies in the certified finite set. -/
theorem least_additional_prime_in_candidates {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hS : extendedCore ⊆ P) :
    ∃ p ∈ P, p ∉ extendedCore ∧ p ∈ additionalPrimeCandidates ∧
      ∀ q ∈ P, q ∉ extendedCore → p ≤ q := by
  obtain ⟨p, hp, hpOut, hlo, hhi, hmin, i, j, a, b, c, d, f, hform⟩ :=
    least_additional_prime_successor hP E hm he hS
  have h := candidate_table i j a b c d f
  rw [hform, Nat.add_sub_cancel] at h
  exact ⟨p, hp, hpOut, h hlo hhi (hP p hp).1, hmin⟩

/-- A divisor of the original integer occurs in the ten-element set. -/
theorem additional_prime_candidates_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16927 : 16927 ∣ n) (h194671 : 194671 ∣ n)
    (h524287 : 524287 ∣ n) :
    ∃ p ∈ additionalPrimeCandidates, p ∣ n := by
  obtain ⟨hP, E, hC⟩ := large_h2_balance h hS he h4 ha h16927 h194671 h524287
  have hz : Nat.Prime 23 := by norm_num
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 23 := by omega
  obtain ⟨p, hp, _, hmem, _⟩ := least_additional_prime_in_candidates hP E h4 he32 hC
  exact ⟨p, hmem, Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)⟩

private def upperCandidates : Finset ℕ := {16777183, 17328127, 24917887, 25745371}

private def checkedUpper (x : ℕ) : Bool :=
  if x < 16777183 then true else if x < 33000000 then
    decide (x ∈ upperCandidates) ||
      ([3, 5, 7, 13, 17, 643, 761] : List ℕ).any (fun d => decide (1 < d ∧ d < x ∧ d ∣ x))
  else true

private def checkUpperRow (i : ℕ) : Bool :=
  allPositions 6 fun j =>
    allPositions 2 fun a =>
      allPositions 2 fun b =>
        allPositions 2 fun c =>
          allPositions 2 fun d =>
            allPositions 2 fun e =>
              checkedUpper (successorForm i j a b c d e - 1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem upper_rows_checked (i : Fin 25) : checkUpperRow i = true := by
  fin_cases i <;> decide

private theorem upper_candidates_of_successor
    (i : Fin 25) (j : Fin 6) (a b c d e : Fin 2) {p : ℕ}
    (hp : p.Prime) (hlow : 16777183 ≤ p) (hhigh : p < 33000000)
    (hform : successorForm i j a b c d e = p + 1) : p ∈ upperCandidates := by
  have hr := upper_rows_checked i
  simp only [checkUpperRow, allPositions, List.all_eq_true, List.mem_range] at hr
  have h := hr j j.isLt a a.isLt b b.isLt c c.isLt d d.isLt e e.isLt
  rw [hform, Nat.add_sub_cancel] at h
  have h' : p ∈ upperCandidates ∨ ∃ q ∈ ([3, 5, 7, 13, 17, 643, 761] : List ℕ),
      1 < q ∧ q < p ∧ q ∣ p := by
    simpa [checkedUpper, not_lt_of_ge hlow, hhigh, Bool.or_eq_true, List.any_eq_true] using h
  rcases h' with h | ⟨q, _, hq1, hqp, hqd⟩
  · exact h
  · exact (Nat.not_prime_of_dvd_of_lt hqd hq1 hqp hp).elim

/-- In fact an additional simple prime lies below 16777183. -/
theorem exists_additional_prime_below_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hS : extendedCore ⊆ P) :
    ∃ p ∈ P, p ∉ extendedCore ∧ p < 16777183 := by
  classical
  by_contra! hn
  apply contradiction_from_supplier_cutoffs hP E hm he hS .largeMinimum
  · intro p hp hx
    have hOut := Finset.disjoint_left.mp (by decide : Disjoint capExcluded extendedCore) hx
    have hlim : ∀ q ∈ capExcluded, q < 16777183 := by decide
    exact (not_lt_of_ge (hn p hp hOut)) (hlim p hx)
  · intro c p hc hp hd
    by_cases hhigh : p < 33000000
    · have hpOut : p ∉ extendedCore := by
        intro hx
        have htab : ∀ q ∈ supplierTargets, ∀ r ∈ extendedCore, ¬ q ∣ r + 1 := by decide
        exact htab c hc p hx hd
      have hlow := hn p hp hpOut
      obtain ⟨i, j, a, b, k, l, f, hform⟩ := restricted_successor hP E hm hS hp
        ((by decide : 1209286 ≤ 16777183).trans hlow) hhigh (by
          intro q hq _ hqle _
          by_contra hqOut
          have hqlo := hn q hq hqOut
          omega)
      have hpm := upper_candidates_of_successor i j a b k l f (hP p hp).1 hlow hhigh hform
      have ht : ∀ q ∈ supplierTargets, ∀ r ∈ upperCandidates,
          q ∣ r + 1 → SupplierProfile.largeMinimum.cutoff q ≤ r := by decide
      exact Or.inl (ht c hc p hpm hd)
    · have ht : ∀ q ∈ supplierTargets, SupplierProfile.largeMinimum.cutoff q ≤ 33000000 := by decide
      exact Or.inl ((ht c hc).trans (not_lt.mp hhigh))

def prunedAdditionalPrimeCandidates : Finset ℕ :=
  additionalPrimeCandidates.filter (· < 16777183)

/-- The least additional simple prime lies in an eight-element set. -/
theorem least_additional_prime_in_pruned_candidates {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hS : extendedCore ⊆ P) :
    ∃ p ∈ P, p ∉ extendedCore ∧ p ∈ prunedAdditionalPrimeCandidates ∧
      ∀ q ∈ P, q ∉ extendedCore → p ≤ q := by
  obtain ⟨p, hp, hpOut, hmem, hmin⟩ := least_additional_prime_in_candidates hP E hm he hS
  obtain ⟨q, hq, hqOut, hqLt⟩ := exists_additional_prime_below_16777183 hP E hm he hS
  exact ⟨p, hp, hpOut, Finset.mem_filter.mpr ⟨hmem, (hmin q hq hqOut).trans_lt hqLt⟩, hmin⟩

/-- In the original formulation, one of the eight primes divides the integer. -/
theorem pruned_additional_prime_candidates_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16927 : 16927 ∣ n) (h194671 : 194671 ∣ n)
    (h524287 : 524287 ∣ n) :
    ∃ p ∈ prunedAdditionalPrimeCandidates, p ∣ n := by
  obtain ⟨hP, E, hC⟩ := large_h2_balance h hS he h4 ha h16927 h194671 h524287
  have hz : Nat.Prime 23 := by norm_num
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 23 := by omega
  obtain ⟨p, hp, _, hmem, _⟩ := least_additional_prime_in_pruned_candidates hP E h4 he32 hC
  exact ⟨p, hmem, Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)⟩

private def narrowCandidates : Finset ℕ := {12408223, 16777183, 17328127}

private def checkedNarrow (x : ℕ) : Bool :=
  if x < 12408223 then true else if x < 24816445 then
    decide (x ∈ narrowCandidates) ||
      ([2, 3, 5, 7, 11, 13, 17, 761] : List ℕ).any (fun d => decide (1 < d ∧ d < x ∧ d ∣ x))
  else true

private def checkNarrowRow (i : ℕ) : Bool :=
  allPositions 6 fun j =>
    allPositions 2 fun a =>
      allPositions 2 fun b =>
        allPositions 2 fun c =>
          allPositions 2 fun d =>
            allPositions 2 fun e =>
              checkedNarrow (successorForm i j a b c d e - 1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem narrow_rows_checked (i : Fin 25) : checkNarrowRow i = true := by
  fin_cases i <;> decide

private theorem narrow_candidates_of_successor
    (i : Fin 25) (j : Fin 6) (a b c d e : Fin 2) {p : ℕ}
    (hp : p.Prime) (hlow : 12408223 ≤ p) (hhigh : p < 24816445)
    (hform : successorForm i j a b c d e = p + 1) : p ∈ narrowCandidates := by
  have hr := narrow_rows_checked i
  simp only [checkNarrowRow, allPositions, List.all_eq_true, List.mem_range] at hr
  have h := hr j j.isLt a a.isLt b b.isLt c c.isLt d d.isLt e e.isLt
  rw [hform, Nat.add_sub_cancel] at h
  have h' : p ∈ narrowCandidates ∨ ∃ q ∈ ([2, 3, 5, 7, 11, 13, 17, 761] : List ℕ),
      1 < q ∧ q < p ∧ q ∣ p := by
    simpa [checkedNarrow, not_lt_of_ge hlow, hhigh, Bool.or_eq_true, List.any_eq_true] using h
  rcases h' with h | ⟨q, _, hq1, hqp, hqd⟩
  · exact h
  · exact (Nat.not_prime_of_dvd_of_lt hqd hq1 hqp hp).elim

theorem exists_additional_prime_below_12408223 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hS : extendedCore ⊆ P) :
    ∃ p ∈ P, p ∉ extendedCore ∧ p < 12408223 := by
  classical
  by_contra! hn
  apply contradiction_from_supplier_cutoffs hP E hm he hS .higherMinimum
  · intro p hp hx
    have hOut := Finset.disjoint_left.mp (by decide : Disjoint capExcluded extendedCore) hx
    have hlim : ∀ q ∈ capExcluded, q < 12408223 := by decide
    exact (not_lt_of_ge (hn p hp hOut)) (hlim p hx)
  · intro c p hc hp hd
    by_cases hhigh : p < 24816445
    · have hpOut : p ∉ extendedCore := by
        intro hx
        have htab : ∀ q ∈ supplierTargets, ∀ r ∈ extendedCore, ¬ q ∣ r + 1 := by decide
        exact htab c hc p hx hd
      have hlow := hn p hp hpOut
      obtain ⟨i, j, a, b, k, l, f, hform⟩ := restricted_successor hP E hm hS hp
        ((by decide : 1209286 ≤ 12408223).trans hlow) (hhigh.trans (by decide)) (by
          intro q hq _ hqle _
          by_contra hqOut
          have hqlo := hn q hq hqOut
          omega)
      have hpm := narrow_candidates_of_successor i j a b k l f (hP p hp).1 hlow hhigh hform
      have ht : ∀ q ∈ supplierTargets, ∀ r ∈ narrowCandidates,
          q ∣ r + 1 → SupplierProfile.higherMinimum.cutoff q ≤ r ∨
            (q = 733 ∧ r = 12408223) := by decide
      exact (ht c hc p hpm hd).imp_right (fun h => Or.inl ⟨Or.inl rfl, h.1, h.2⟩)
    · have ht : ∀ q ∈ supplierTargets, SupplierProfile.higherMinimum.cutoff q ≤ 24816445 := by decide
      exact Or.inl ((ht c hc).trans (not_lt.mp hhigh))

def finalAdditionalPrimeCandidates : Finset ℕ :=
  additionalPrimeCandidates.filter (· < 12408223)

/-- The least additional simple prime lies in an seven-element set. -/
theorem least_additional_prime_in_final_candidates {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hS : extendedCore ⊆ P) :
    ∃ p ∈ P, p ∉ extendedCore ∧ p ∈ finalAdditionalPrimeCandidates ∧
      ∀ q ∈ P, q ∉ extendedCore → p ≤ q := by
  obtain ⟨p, hp, hpOut, hmem, hmin⟩ := least_additional_prime_in_candidates hP E hm he hS
  obtain ⟨q, hq, hqOut, hqLt⟩ := exists_additional_prime_below_12408223 hP E hm he hS
  exact ⟨p, hp, hpOut, Finset.mem_filter.mpr ⟨hmem, (hmin q hq hqOut).trans_lt hqLt⟩, hmin⟩

/-- In the original formulation, one of the seven primes divides the integer. -/
theorem final_additional_prime_candidates_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16927 : 16927 ∣ n) (h194671 : 194671 ∣ n)
    (h524287 : 524287 ∣ n) :
    ∃ p ∈ finalAdditionalPrimeCandidates, p ∣ n := by
  obtain ⟨hP, E, hC⟩ := large_h2_balance h hS he h4 ha h16927 h194671 h524287
  have hz : Nat.Prime 23 := by norm_num
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 23 := by omega
  obtain ⟨p, hp, _, hmem, _⟩ := least_additional_prime_in_final_candidates hP E h4 he32 hC
  exact ⟨p, hmem, Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)⟩

set_option maxHeartbeats 3500000 in
/-- A simple prime outside the compulsory set lies below 8951737. -/
theorem exists_additional_prime_below_8951737 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hS : extendedCore ⊆ P) :
    ∃ p ∈ P, p ∉ extendedCore ∧ p < 8951737 := by
  classical
  by_contra! hn
  apply contradiction_from_supplier_cutoffs hP E hm he hS .largestMinimum
  · intro p hp hx
    have hpout := Finset.disjoint_left.mp (by decide : Disjoint capExcluded extendedCore) hx
    have ht : ∀ q ∈ capExcluded, q < 8951737 := by decide
    exact (not_lt_of_ge (hn p hp hpout)) (ht p hx)
  · intro c p hc hp hd
    by_cases hhigh : p < 33000000
    · have hpOut : p ∉ extendedCore := by
        intro hx
        have ht : ∀ q ∈ supplierTargets, ∀ r ∈ extendedCore, ¬ q ∣ r + 1 := by decide
        exact ht c hc p hx hd
      have hlow := hn p hp hpOut
      obtain ⟨i, j, a, b, k, l, f, hform⟩ := restricted_successor hP E hm hS hp
        ((by decide : 1209286 ≤ 8951737).trans hlow) hhigh (by
          intro q hq _ _ hqd
          by_contra hqOut
          have hct : ∀ r ∈ supplierTargets, r.Prime ∧ 733 ≤ r ∧ r ≤ 524287 := by
            intro r hr
            simp only [supplierTargets, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
          obtain ⟨hcp, hcLo, hcHi⟩ := hct c hc
          have hqLo := hn q hq hqOut
          have hcop := (Nat.coprime_primes hcp (hP q hq).1).mpr (by omega : c ≠ q)
          have hle := Nat.le_of_dvd (Nat.succ_pos p) (hcop.mul_dvd_of_dvd_of_dvd hd hqd)
          have hmul := Nat.mul_le_mul hcLo hqLo
          omega)
      by_cases hsmall : p < 20000000
      · have hmem := candidate_table i j a b k l f
          ((by decide : 1209286 ≤ 8951737).trans (show 8951737 ≤ successorForm i j a b k l f - 1 by
            simpa only [hform, Nat.add_sub_cancel] using hlow))
          (by simpa only [hform, Nat.add_sub_cancel] using hsmall)
          (by simpa only [hform, Nat.add_sub_cancel] using (hP p hp).1)
        have htable : ∀ q ∈ supplierTargets, ∀ r ∈ additionalPrimeCandidates,
            8951737 ≤ r → q ∣ r + 1 →
              SupplierProfile.largestMinimum.cutoff q ≤ r ∨
                (q = 733 ∧ r = 12408223) ∨ (q = 8461 ∧ r = 8951737) := by decide
        exact (htable c hc p (by simpa only [hform, Nat.add_sub_cancel] using hmem) hlow hd).imp_right
          (fun h => h.elim (fun a => Or.inl ⟨Or.inr rfl, a.1, a.2⟩)
            (fun a => Or.inr ⟨rfl, a.1, a.2⟩))
      · have hmem := upper_candidates_of_successor i j a b k l f (hP p hp).1 (by omega) hhigh hform
        have htable : ∀ q ∈ supplierTargets, ∀ r ∈ upperCandidates,
            q ∣ r + 1 → SupplierProfile.largestMinimum.cutoff q ≤ r ∨
              (q = 733 ∧ r = 12408223) ∨ (q = 8461 ∧ r = 8951737) := by decide
        exact (htable c hc p hmem hd).imp_right
          (fun h => h.elim (fun a => Or.inl ⟨Or.inr rfl, a.1, a.2⟩)
            (fun a => Or.inr ⟨rfl, a.1, a.2⟩))
    · have ht : ∀ q ∈ supplierTargets, SupplierProfile.largestMinimum.cutoff q ≤ 33000000 := by decide
      exact Or.inl ((ht c hc).trans (not_lt.mp hhigh))

/-- The least simple prime outside the compulsory set belongs to six candidates. -/
theorem least_additional_prime_in_six_candidates {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hS : extendedCore ⊆ P) :
    ∃ p ∈ P, p ∉ extendedCore ∧
      p ∈ ({1685503, 3113647, 4315903, 4826071, 4845823, 6229471} : Finset ℕ) ∧
      ∀ q ∈ P, q ∉ extendedCore → p ≤ q := by
  obtain ⟨p, hp, hout, hmem, hmin⟩ := least_additional_prime_in_candidates hP E hm he hS
  obtain ⟨q, hq, hqout, hqLt⟩ := exists_additional_prime_below_8951737 hP E hm he hS
  have ht : additionalPrimeCandidates.filter (· < 8951737) ⊆
      ({1685503, 3113647, 4315903, 4826071, 4845823, 6229471} : Finset ℕ) := by decide
  exact ⟨p, hp, hout, ht (Finset.mem_filter.mpr ⟨hmem, (hmin q hq hqout).trans_lt hqLt⟩), hmin⟩

/-- In the original formulation, one of six additional primes divides the integer. -/
theorem six_additional_prime_candidates_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16927 : 16927 ∣ n) (h194671 : 194671 ∣ n)
    (h524287 : 524287 ∣ n) :
    ∃ p ∈ ({1685503, 3113647, 4315903, 4826071, 4845823, 6229471} : Finset ℕ), p ∣ n := by
  obtain ⟨hP, E, hC⟩ := large_h2_balance h hS he h4 ha h16927 h194671 h524287
  have hz : Nat.Prime 23 := by norm_num
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 23 := by omega
  obtain ⟨p, hp, _, hmem, _⟩ := least_additional_prime_in_six_candidates hP E h4 he32 hC
  exact ⟨p, hmem, Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)⟩

end OMA.Erdos1052Z23With16927And524287
