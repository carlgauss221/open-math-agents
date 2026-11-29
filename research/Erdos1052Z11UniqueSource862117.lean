import Erdos1052Z11No862117BinarySource
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11UniqueSource862117
open scoped BigOperators
open private prime_71843 from Erdos1052Z11Index71843Exclusion
open OMA.Erdos1052Z11No862117BinarySource (no_862117_binary_source)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxRecDepth 16384
set_option maxHeartbeats 400000

private def compositeFactor : ℕ → ℕ
  | 1 => 7
  | 2 => 3
  | 3 => 29
  | 4 => 5
  | 5 => 3
  | 6 => 67
  | 7 => 53
  | 8 => 3
  | 9 => 5
  | 10 => 719
  | 11 => 3
  | 12 => 37
  | 13 => 11
  | 14 => 3
  | 15 => 7
  | _ => 0

private def goodCell (k : ℕ) : Bool :=
  if 0 < k then
    let p := 1724234 * k - 1
    let d := compositeFactor k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verifySmall : (List.range 16).all goodCell = true := by decide +kernel

private theorem two_dvd_succ {p : ℕ} (hp : Odd p) : 2 ∣ p + 1 := by
  obtain ⟨a, ha⟩ := hp
  exact ⟨a + 1, by omega⟩

private theorem source_cofactor {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 862117 ∣ p + 1) : ∃ k, p + 1 = 1724234 * k := by
  have h2 := two_dvd_succ (hp.odd_of_ne_two hp2)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 862117) h2 hd

private theorem cofactor_pos {p k : ℕ} (h : p + 1 = 1724234 * k) : 0 < k := by
  by_contra! h0
  simp [Nat.eq_zero_of_le_zero h0] at h

theorem lower_bound {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 862117 ∣ p + 1) :
    27587743 ≤ p := by
  by_contra! hbound
  obtain ⟨k, hk⟩ := source_cofactor hp hp2 hd
  have lo := cofactor_pos hk
  have hi : k < 16 := by
    by_contra! h
    have hlarge : 27587744 ≤ 1724234 * k := Nat.mul_le_mul_left 1724234 h
    rw [← hk] at hlarge
    exact (by decide : ¬ 27587744 ≤ 27587743) (hlarge.trans (Nat.succ_le_of_lt hbound))
  have h : goodCell k = true := List.all_eq_true.mp verifySmall k (List.mem_range.mpr hi)
  have heq : 1724234 * k - 1 = p := by simp only [← hk, Nat.add_sub_cancel]
  have hfac : 1 < compositeFactor k ∧ compositeFactor k < p ∧ compositeFactor k ∣ p :=
    of_decide_eq_true (by simpa only [goodCell, if_pos lo, heq] using h)
  exact Nat.not_prime_of_dvd_of_lt hfac.2.2 hfac.1 hfac.2.1 hp

private theorem prime862117 : Nat.Prime 862117 := by
  apply prime_of_lucas_list (a := 14) (fuel := 21) (by decide)
    [2, 2, 3, 71843] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_71843 | norm_num

private theorem supported_eleven {e : ℕ} (c : ℕ) (hc : c.Prime) (hd : c ∣ 11 ^ e) :
    c ∈ ({11} : Finset ℕ) := by
  exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc
    (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))

private theorem no_source_of_odd_period {q a d k : ℕ}
    (hPeriod : (a : ZMod q) ^ d = 1) (hOdd : Odd d)
    (hNe : (-1 : ZMod q) ≠ 1) : ¬ q ∣ a ^ k + 1 := by
  intro hd
  have hc := (ZMod.natCast_eq_zero_iff (a ^ k + 1) q).mpr hd
  have hz : (a : ZMod q) ^ k + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hc
  have hNeg : (a : ZMod q) ^ k = -1 := eq_neg_of_add_eq_zero_left hz
  have hOne : ((a : ZMod q) ^ k) ^ d = 1 := by
    rw [← pow_mul, mul_comm k d, pow_mul, hPeriod, one_pow]
  rw [hNeg, hOdd.neg_pow, one_pow] at hOne
  exact hNe hOne

private theorem no_repeated_source {e : ℕ} (he : e % 4 = 2) :
    ¬ 862117 ∣ 1 + 11 ^ e := by
  have hMod : 121 ^ 71843 ≡ 1 [MOD 862117] := by
    have h := squarePower_modEq 862117 121 17 71843 (by decide)
    have hr : squarePower 862117 121 17 71843 = 1 := by decide
    rw [hr] at h
    exact h.symm
  have hPeriod : (121 : ZMod 862117) ^ 71843 = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (121 ^ 71843) 1 862117).mpr hMod
  have h₁ : ¬ 862117 ∣ 121 ^ (e / 2) + 1 :=
    no_source_of_odd_period hPeriod (by decide) (by decide)
  intro hd
  apply h₁
  rw [show (121 : ℕ) = 11 ^ 2 by decide, ← pow_mul]
  have he2 : 2 * (e / 2) = e := by omega
  rw [he2, add_comm]
  exact hd

theorem simple_source_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h862117 : 862117 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 862117 ∣ p + 1 ∧
      27587743 ≤ p := by
  have hb := no_862117_binary_source hP E hm
  have hr := no_repeated_source he
  have d : 862117 ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) h862117).mul_left _
  have hprod : 862117 ∣ ∏ p ∈ P, (p + 1) :=
    (prime862117.dvd_mul.mp d).resolve_left fun hs => (prime862117.dvd_mul.mp hs).elim hb hr
  obtain ⟨p, hp, hq⟩ := (prime862117.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hprod
  have bounds := lower_bound (hP p hp).1 (hP p hp).2 hq
  refine ⟨p, ⟨hp, hq, bounds⟩, ?_⟩
  intro q hq'
  have F3 := (facts hP (supported_eleven (e := e)) E).2.2.1
  exact F3 862117 prime862117 (by decide) (by decide) q hq'.1 p hp hq'.2.1 hq

/-- In the 862117 branch, this divisor has a unique simple supplier. -/
theorem simple_source {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (h862117 : 862117 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 862117 ∣ p + 1 ∧
      27587743 ≤ p := by
  obtain ⟨hz, hsimple⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzP : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hz, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzP (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  obtain ⟨p, hp, hu⟩ := simple_source_of_balance hP hm he E
    (memP prime862117 (by decide) (by decide) h862117)
  have hpf : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp hp.1).1
  have hp11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hp.1).2
  refine ⟨p, ⟨(hP p hp.1).1, Nat.dvd_of_mem_primeFactors hpf,
    hsimple p hpf (hP p hp.1).2 hp11, hp.2⟩, ?_⟩
  intro q hq
  have hq2 : q ≠ 2 := by intro hn; subst q; norm_num at hq
  have hq11 : q ≠ 11 := by intro hn; subst q; norm_num at hq
  exact hu q ⟨memP hq.1 hq2 hq11 hq.2.1, hq.2.2.2⟩

end OMA.Erdos1052Z11UniqueSource862117
