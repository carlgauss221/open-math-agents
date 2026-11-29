import Erdos1052H2Z23Source1168953960703

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z23With16927And194671 (core)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.Erdos1052Z23Suppliers (has_supplier_of_mod_four_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The enlarged core when 9087613927423 supplies 16927. -/
def coreWith9087613927423 : Finset ℕ := insert 9087613927423 coreWith1168953960703

/-- Adding 9087613927423 forces every further simple prime to be at least 33396789190131. -/
theorem extra_prime_ge_33396789190131_of_9087613927423 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith9087613927423 ⊆ P) {p : ℕ} (hp : p ∈ P)
    (hout : p ∉ coreWith9087613927423) : 33396789190131 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (33396789190130 : ℚ)) *
      ∏ r ∈ coreWith9087613927423, (1 + 1 / (r : ℚ)) := by
    norm_num [coreWith9087613927423, coreWith1168953960703, coreWith283904049151, coreWith797372287, core198,
      extendedCore, core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num) E hCore hcut p hp hout)

-- The arithmetic certificate supplies a proper divisor for every value in the interval.
private def divisor (i : Fin 11) (j : Fin 3) : ℕ :=
  (![![0, 2, 2], ![0, 3, 4423], ![3, 5, 0], ![13, 3, 0], ![3, 11, 0], ![5, 3, 0], ![3, 5, 0], ![37, 0, 0], ![3, 0, 0], ![5, 0, 0], ![3, 0, 0]] : Fin 11 → Fin 3 → ℕ) i j

private def verified (i : Fin 11) (j : Fin 3) : Bool :=
  let p := 9087613927423 * (2 ^ (i : ℕ) * 23 ^ (j : ℕ)) - 1
  let d := divisor i j
  if 33396789190131 ≤ p ∧ p < 18611433323362303 then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private theorem checked (i : Fin 11) (j : Fin 3) : verified i j = true := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem no_small_supplier {p : ℕ} (i : Fin 11) (j : Fin 3)
    (heq : p + 1 = 9087613927423 * (2 ^ (i : ℕ) * 23 ^ (j : ℕ)))
    (hlo : 33396789190131 ≤ p) (hhi : p < 18611433323362303) : ¬ p.Prime := by
  have h := checked i j
  have htest : 33396789190131 ≤ p ∧ p < 18611433323362303 := ⟨hlo, hhi⟩
  have hd : 1 < divisor i j ∧ divisor i j < p ∧ divisor i j ∣ p := by
    apply of_decide_eq_true
    simpa only [verified, ← heq, Nat.add_sub_cancel, if_pos htest] using h
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1

private theorem prime_support_23 {e : ℕ} :
    ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
  fun _ hr hd => Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))

/-- Every simple supplier of 9087613927423 is at least 18611433323362303. -/
theorem supplier_9087613927423_ge_18611433323362303 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : coreWith9087613927423 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 9087613927423 ∣ p + 1) :
    18611433323362303 ≤ p := by
  by_contra! hhi
  have hpc : p ∉ coreWith9087613927423 := fun h =>
    ((by decide : ∀ r ∈ coreWith9087613927423, ¬ 9087613927423 ∣ r + 1) p h) hd
  have hlo := extra_prime_ge_33396789190131_of_9087613927423 hP E hC hp hpc
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
  have htlt : t < 2048 := by
    clear * - hhi ht
    omega
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP prime_support_23 E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm
  have hsupply : ∀ r ∈ coreWith9087613927423, r < 2048 → r = 5 ∨ ∃ s ∈ coreWith9087613927423, r ∣ s + 1 := by
    decide
  have htprimes (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
    by_contra hr23
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrlt := (Nat.le_of_dvd htpos hrd).trans_lt htlt
    have hrc : r ∈ coreWith9087613927423 := by
      by_contra hc
      have hrge := extra_prime_ge_33396789190131_of_9087613927423 hP E hC hrP hc
      clear * - hrlt hrge
      omega
    rcases hsupply r hrc hrlt with h5 | ⟨s, hsc, hsd⟩
    · exact h5no p hp (h5 ▸ hdr)
    · have hpEq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hC hsc) hdr hsd
      exact hpc (hpEq ▸ hsc)
  obtain ⟨a, b, hab⟩ := two_pow_mul_pow_of_odd_primes_eq (M := t) (z := 23)
    (Nat.ne_of_gt htpos) htprimes
  have h2le := Nat.le_of_dvd htpos (hab ▸ dvd_mul_right (2 ^ a) (23 ^ b))
  have h23le := Nat.le_of_dvd htpos (hab ▸ dvd_mul_left (23 ^ b) (2 ^ a))
  have ha : a < 11 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - h h2le htlt
    omega
  have hb : b < 3 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - h h23le htlt
    omega
  exact no_small_supplier ⟨a, ha⟩ ⟨b, hb⟩ (ht.trans (congrArg (9087613927423 * ·) hab))
    hlo hhi (hP p hp).1

/-- For even e, the simple supplier of 9087613927423 exists and is unique. -/
theorem unique_supplier_of_9087613927423 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : coreWith9087613927423 ⊆ P) :
    ∃! p, p ∈ P ∧ 9087613927423 ∣ p + 1 ∧ 18611433323362303 ≤ p := by
  have hmEven : 2 ∣ m := by
    clear * - hm
    omega
  have h198 : 9087613927423 ∈ P := hC (by decide)
  obtain ⟨p, hp, hd⟩ := has_supplier_of_mod_four_three hP E hmEven he h198 (by decide)
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP prime_support_23 E
  refine ⟨p, ⟨hp, hd, supplier_9087613927423_ge_18611433323362303 hP E hm hC hp hd⟩, ?_⟩
  intro q hq
  exact F3 9087613927423 (hP _ h198).1 (by decide) (by decide) q hq.1 p hp hq.2.1 hd

/-- The other three low candidates cannot coexist with 9087613927423. -/
theorem excludes_other_small_candidates_of_9087613927423 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith9087613927423 ⊆ P) :
    ∀ p ∈ ({18174082678783, 20999695361023, 26992683587983} : Finset ℕ), p ∉ P := by
  intro p hp hpp
  have hdata : p < 33396789190131 ∧ p ∉ coreWith9087613927423 :=
    (by decide : ∀ r ∈ ({18174082678783, 20999695361023, 26992683587983} : Finset ℕ),
      r < 33396789190131 ∧ r ∉ coreWith9087613927423) p hp
  exact (not_lt_of_ge (extra_prime_ge_33396789190131_of_9087613927423 hP E hCore hpp hdata.2))
    hdata.1

/-- In the branch with 9087613927423, the two smallest previous suppliers of 138657247 are excluded. -/
theorem supplier_138657247_cases_with_9087613927423 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hCore : coreWith9087613927423 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 138657247 ∣ p + 1) :
    p = 150220152141823 ∨ p = 19866615120756223 ∨ 38451664291238017 ≤ p := by
  have hCore283 : coreWith283904049151 ⊆ P :=
    (by decide : coreWith283904049151 ⊆ coreWith9087613927423).trans hCore
  have hout : p ∉ coreWith9087613927423 := fun h =>
    ((by decide : ∀ r ∈ coreWith9087613927423, ¬ 138657247 ∣ r + 1) p h) hd
  have hlo := extra_prime_ge_33396789190131_of_9087613927423 hP E hCore hp hout
  rcases supplier_138657247_cases_with_283904049151 hP E hm he hCore283 hp hd with h | h
  · exact (show ∀ r ∈ ({18174082678783, 26992683587983, 150220152141823, 19866615120756223} :
          Finset ℕ), 33396789190131 ≤ r →
          r = 150220152141823 ∨ r = 19866615120756223 ∨ 38451664291238017 ≤ r from by decide) p h hlo
  · exact Or.inr (Or.inr h)

end OMA.Erdos1052Z23With16927And524287
