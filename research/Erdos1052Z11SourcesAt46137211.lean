import Erdos1052Z11DivisorsAt10307263
import Erdos1052Z11UniqueSource46137211
import Erdos1052Z11Source127Without1783
import Mathlib.FieldTheory.Finite.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourcesAt46137211

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103 coreWith461 coreWith922)
open OMA.Erdos1052Z11NextUpperAfter7496191 (coreWith749)
open OMA.Erdos1052Z11CompatibleDivisorsAfter7496191 (further_prime_ge_of_10307263)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private supported_dvd from Erdos1052Z11Source127Without1783

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private theorem five_dvd_seed {m : ℕ} (hm4 : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

private theorem small_cofactor_supported {m e p c k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hp : p ∈ P) (hc : 2704592 < c) (hk : p + 1 = (2 * c) * k)
    (hkPos : 0 < k) (hkLt : k < 1024) :
    k ∣ 2 ^ 11 * 11 ^ 3 := by
  obtain ⟨F1, _, F3, F4, _, _, _, F8⟩ := facts hP (supported_eleven (e := e)) E
  have hC749 : coreWith749 ⊆ P :=
    fun _ hr => hC (Finset.mem_insert_of_mem hr)
  have hCut := further_prime_ge_of_10307263 hP E hC749
    (hC (Finset.mem_insert_self 10307263 coreWith749))
  have hsmall : ∀ r ∈ coreWith103, r < 1024 →
      r = 5 ∨ r = 61 ∨ ∃ u ∈ coreWith103, r ∣ u + 1 ∧ u + 1 ≤ 2704592 := by
    decide +kernel
  refine supported_dvd hkPos (hkLt.trans (by decide)) (by decide) (by decide) (by decide) ?_
  intro r hr hr2 hr11 hrd
  have hd : r ∣ p + 1 := hk ▸ hrd.mul_left (2 * c)
  have hrSmall := (Nat.le_of_dvd hkPos hrd).trans_lt hkLt
  have hr11' : r ∉ ({11} : Finset ℕ) := by simpa using hr11
  have hrP := F1 r hr hr2 hr11' p hp hd
  have hrC : r ∈ coreWith103 := by
    by_contra h
    exact (not_le_of_gt (hrSmall.trans (by decide))) (hCut r hrP h)
  exfalso
  rcases hsmall r hrC hrSmall with rfl | rfl | ⟨u, hu, hud, huSmall⟩
  · exact F4 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) p hp hd
  · exact F8 61 (by decide) (by decide) (by decide)
      (sixty_one_dvd_eleven_pow_add_one he4) p hp hd
  · have heq := F3 r hr hr2 hr11' p hp u (hC hu) hd hud
    have hcd : c ∣ p + 1 := hk ▸ (by simpa only [mul_assoc] using (dvd_mul_right c k).mul_left 2)
    exact (not_le_of_gt (huSmall.trans_lt hc))
      (Nat.le_of_dvd (Nat.succ_pos _) (heq ▸ hcd))

private def witness922 : ℕ → ℕ
  | 1 => 317
  | 2 | 8 | 11 | 32 | 44 | 128 | 176 | 242 | 512 | 704 | 968 => 3
  | 4 | 256 => 7
  | 16 => 5059
  | 22 => 7517
  | 64 => 11
  | 88 => 5
  | 121 => 13
  | 484 => 383
  | _ => 0

private def cell (c : ℕ) (exceptions : Finset ℕ) (witness : ℕ → ℕ) (k : ℕ) : Bool :=
  if 0 < k ∧ k ∣ 2 ^ 11 * 11 ^ 3 ∧ k ∉ exceptions then
    let p := 2 * c * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem source_cases {m e p c K : ℕ} {P : Finset ℕ} {exceptions : Finset ℕ}
    {witness : ℕ → ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hp : p ∈ P) (hc : 2704592 < c) (hpc : c.Prime) (hd : c ∣ p + 1)
    (hK : K ≤ 1024) (hCert : (List.range K).all (cell c exceptions witness) = true) :
    ∃ k, p + 1 = 2 * c * k ∧ (k ∈ exceptions ∨ K ≤ k) := by
  have hcop := (Nat.coprime_primes Nat.prime_two hpc).mpr (by omega)
  obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2 hcop hd
  refine ⟨k, hk, ?_⟩
  by_contra! hn
  obtain ⟨hkNot, hkLt⟩ := hn
  have hkPos : 0 < k := by
    by_contra! h
    have hkZero : k = 0 := by omega
    simp [hkZero] at hk
  have hSmooth := small_cofactor_supported hP E hm4 he4 hC hp hc hk hkPos (hkLt.trans_le hK)
  have ht := List.all_eq_true.mp hCert k (List.mem_range.mpr hkLt)
  have hForm : 2 * c * k - 1 = p := by omega
  have hD : 1 < witness k ∧ witness k < p ∧ witness k ∣ p := of_decide_eq_true (by
    simpa only [cell, if_pos (show 0 < k ∧ k ∣ 2 ^ 11 * 11 ^ 3 ∧ k ∉ exceptions from
      ⟨hkPos, hSmooth, hkNot⟩), hForm] using ht)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 (hP p hp).1

private theorem unique_simple_source {m e c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hc : c ∈ P) (hc11 : c ≠ 11)
    (hTwo : ¬ c ∣ 2 ^ m + 1) (hEleven : ¬ c ∣ 1 + 11 ^ e) :
    ∃! p, p ∈ P ∧ c ∣ p + 1 := by
  obtain ⟨hcPrime, hc2⟩ := hP c hc
  have hd : c ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hc).mul_left _
  have hProd := (hcPrime.dvd_mul.mp hd).resolve_left
    (fun h => (hcPrime.dvd_mul.mp h).elim hTwo hEleven)
  obtain ⟨p, hp, hSrc⟩ := (hcPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hProd
  have F3 := (facts hP (supported_eleven (e := e)) E).2.2.1
  exact ⟨p, ⟨hp, hSrc⟩, fun r hr => F3 c hcPrime hc2 (by simpa using hc11)
    r hr.1 p hp hr.2 hSrc⟩

private theorem seven_dvd_exponent922 {a k : ℕ} (hq : Nat.Prime 92274421)
    (ha : a = 2 ∨ a = 11) (hd : 92274421 ∣ a ^ k + 1) : 7 ∣ k := by
  let _ : Fact (Nat.Prime 92274421) := ⟨hq⟩
  have hn : (a : ZMod 92274421) ≠ 0 := by
    have hnd : ¬ 92274421 ∣ a := by rcases ha with rfl | rfl <;> decide
    exact fun h => hnd ((ZMod.natCast_eq_zero_iff a 92274421).mp h)
  have hTest : ¬ squarePower 92274421 a 24 13182060 ≡ 1 [MOD 92274421] := by
    rcases ha with rfl | rfl <;> decide +kernel
  have hOrd : 7 ∣ orderOf (a : ZMod 92274421) := by
    by_contra h
    have hC := (Nat.prime_seven.coprime_iff_not_dvd.mpr h)
    have ht : orderOf (a : ZMod 92274421) ∣ 7 * 13182060 :=
      ZMod.orderOf_dvd_card_sub_one hn
    have hPeriod := (orderOf_dvd_iff_pow_eq_one.mp (hC.symm.dvd_of_dvd_mul_left ht))
    have hMod : a ^ 13182060 ≡ 1 [MOD 92274421] :=
      (ZMod.natCast_eq_natCast_iff (a ^ 13182060) 1 92274421).mp (by simpa using hPeriod)
    exact hTest ((squarePower_modEq _ _ _ _ (by decide)).trans hMod)
  have hz := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 92274421).mpr hd
  have hNeg : (a : ZMod 92274421) ^ k = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hz
  have hOne : (a : ZMod 92274421) ^ (2 * k) = 1 := by
    rw [mul_comm, pow_mul, hNeg]
    norm_num
  exact ((Nat.prime_seven.dvd_mul.mp
    (hOrd.trans (orderOf_dvd_of_pow_eq_one hOne))).resolve_left (by decide))

private theorem twenty_nine_dvd_seed {a k : ℕ} (hk4 : k % 4 = 2)
    (hk7 : 7 ∣ k) (ha : a = 2 ∨ a = 11) : 29 ∣ a ^ k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 14 * (2 * j + 1) := ⟨k / 28, by omega⟩
  rw [hj, pow_mul]
  have hd : 29 ∣ a ^ 14 + 1 := by rcases ha with rfl | rfl <;> decide +kernel
  simpa only [one_pow] using hd.trans
    ((show Odd (2 * j + 1) from ⟨j, rfl⟩).nat_add_dvd_pow_add_pow (a ^ 14) 1)

/-- Both seeds would require 29 in the core if they supplied 92274421.
Its unique simple source is 64961192383 or at least 188978014207. -/
theorem unique_source922_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hc : 92274421 ∈ P) :
    ∃! p, p ∈ P ∧ 92274421 ∣ p + 1 ∧ (p = 64961192383 ∨ 188978014207 ≤ p) := by
  have hC749 : coreWith749 ⊆ P := fun _ hr => hC (Finset.mem_insert_of_mem hr)
  have h103 : 10307263 ∈ P := hC (Finset.mem_insert_self _ _)
  have hNo29 : 29 ∉ P := fun h => (by decide : ¬ 30523381 ≤ 29)
    (further_prime_ge_of_10307263 hP E hC749 h103 29 h (by decide))
  obtain ⟨_, F2, _, _, _, _, F7, _⟩ := facts hP (supported_eleven (e := e)) E
  have hb : ¬ 92274421 ∣ 2 ^ m + 1 := fun hd =>
    hNo29 (F2 29 (by decide) (by decide) (by decide)
      (twenty_nine_dvd_seed hm4 (seven_dvd_exponent922 (hP _ hc).1 (Or.inl rfl) hd) (Or.inl rfl)))
  have he : ¬ 92274421 ∣ 1 + 11 ^ e := by
    intro hd
    have hd' : 92274421 ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hd
    have h29 := twenty_nine_dvd_seed he4 (seven_dvd_exponent922 (hP _ hc).1 (Or.inr rfl) hd') (Or.inr rfl)
    exact hNo29 (F7 29 (by decide) (by decide) (by decide) (by simpa only [Nat.add_comm] using h29))
  obtain ⟨p, ⟨hp, hSrc⟩, hu⟩ := unique_simple_source hP E hc (by decide) hb he
  obtain ⟨k, hk, hcases⟩ := source_cases hP E hm4 he4 hC hp (by decide) (hP _ hc).1 hSrc
    (K := 1024) (exceptions := {352}) (witness := witness922) (by decide) (by decide +kernel)
  refine ⟨p, ⟨hp, hSrc, ?_⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩
  rcases hcases with hEq | hFar
  · left
    have h : k = 352 := Finset.mem_singleton.mp hEq
    omega
  · right
    omega

private theorem prime30271 : Nat.Prime 30271 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide)
    [2, 3, 5, 1009] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime228223 : Nat.Prime 228223 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide)
    [2, 3, 3, 31, 409] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime493567 : Nat.Prime 493567 := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 3, 82261] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

private theorem prime524287 : Nat.Prime 524287 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide)
    [2, 3, 3, 3, 7, 19, 73] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime1048573 : Nat.Prime 1048573 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 2, 3, 3, 3, 7, 19, 73] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime1331923 : Nat.Prime 1331923 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 3, 221987] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

private theorem prime2704591 : Nat.Prime 2704591 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide)
    [2, 3, 3, 3, 3, 3, 3, 5, 7, 53] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime7496191 : Nat.Prime 7496191 := by
  apply prime_of_lucas_list (a := 17) (fuel := 23) (by decide)
    [2, 3, 3, 5, 13, 43, 149] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime10307263 : Nat.Prime 10307263 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide)
    [2, 3, 7, 245411] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime46137211 : Nat.Prime 46137211 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide)
    [2, 3, 5, 7, 83, 2647] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime77948683 : Nat.Prime 77948683 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide)
    [2, 3, 7, 1855921] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime87093247 : Nat.Prime 87093247 := by
  apply prime_of_lucas_list (a := 6) (fuel := 27) (by decide)
    [2, 3, 1061, 13681] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime92274421 : Nat.Prime 92274421 := by
  apply prime_of_lucas_list (a := 10) (fuel := 27) (by decide)
    [2, 2, 3, 5, 7, 83, 2647] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Transfer the exclusions, the two unique sources and the lower cutoff to
the integer itself when its simple prime divisors include the enlarged core. -/
theorem divisors_and_sources_of_unitary_perfect {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ p ∈ coreWith103, p ∣ n) (h461 : 46137211 ∣ n) :
    (¬ 77948683 ∣ n ∧ ¬ 87093247 ∣ n) ∧
    (∃! p, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ∣ n ∧ 46137211 ∣ p + 1 ∧
      (p = 92274421 ∨ 94489008127 ≤ p)) ∧
    (92274421 ∣ n →
      (∃! p, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ∣ n ∧ 92274421 ∣ p + 1 ∧
        (p = 64961192383 ∨ 188978014207 ≤ p)) ∧
      ∀ p, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWith922 → 3999162979 ≤ p) := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h
      (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hspec {p : ℕ} (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ∣ n := by
    obtain ⟨hp0, hp11⟩ := Finset.mem_filter.mp hp
    exact ⟨(hP p hp).1, (hP p hp).2, by simpa using hp11,
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp0)⟩
  have hCorePrime : ∀ p ∈ coreWith103, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 := by
    intro p hp
    have hSet : coreWith103 =
        {3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 30271, 228223, 493567,
          524287, 1048573, 1331923, 2704591, 7496191, 10307263} := by decide
    rw [hSet] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact ⟨prime30271, by decide, by decide⟩
    · exact ⟨prime228223, by decide, by decide⟩
    · exact ⟨prime493567, by decide, by decide⟩
    · exact ⟨prime524287, by decide, by decide⟩
    · exact ⟨prime1048573, by decide, by decide⟩
    · exact ⟨prime1331923, by decide, by decide⟩
    · exact ⟨prime2704591, by decide, by decide⟩
    · exact ⟨prime7496191, by decide, by decide⟩
    · exact ⟨prime10307263, by decide, by decide⟩
  have hC : coreWith103 ⊆ P := by
    intro p hp
    obtain ⟨hpPrime, h2, h11⟩ := hCorePrime p hp
    exact hmem hpPrime h2 h11 (hD p hp)
  have h461' := hmem prime46137211 (by decide) (by decide) h461
  have hC461 : coreWith461 ⊆ P := Finset.insert_subset h461' hC
  obtain ⟨h779, h870⟩ := Erdos1052Z11DivisorsAt10307263.excludes_of_46137211 hP E hC461
  have hC749 : coreWith749 ⊆ P := fun _ hr => hC (Finset.mem_insert_of_mem hr)
  have h103 : 10307263 ∈ P := hC (Finset.mem_insert_self _ _)
  have hCoreThird : ∀ r ∈ coreWith103, r ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core →
      r ≠ 228223 → 493567 ≤ r := by decide
  have hThird (r : ℕ) (hr : r ∈ P) (hout : r ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core)
      (hne : r ≠ 228223) : 493567 ≤ r := by
    by_cases hrCore : r ∈ coreWith103
    · exact hCoreThird r hrCore hout hne
    · exact (by decide : 493567 ≤ 30523381).trans
        (further_prime_ge_of_10307263 hP E hC749 h103 r hr hrCore)
  obtain ⟨p, ⟨hp, hSrc, hcases⟩, hu⟩ :=
    OMA.Erdos1052Z11UniqueSource46137211.unique_source_cases_of_balance
      hP E hm4 he4 hC749 hThird h461'
  obtain ⟨hpPrime, hp2, hp11, hpd⟩ := hspec hp
  refine ⟨⟨fun hd => h779 (hmem prime77948683 (by decide) (by decide) hd),
    fun hd => h870 (hmem prime87093247 (by decide) (by decide) hd)⟩,
    ⟨p, ⟨hpPrime, hp2, hp11, hpd, hSrc, hcases⟩, ?_⟩, ?_⟩
  · rintro r ⟨hrPrime, hr2, hr11, hrd, hrs, hrc⟩
    exact hu r ⟨hmem hrPrime hr2 hr11 hrd, hrs, hrc⟩
  · intro h922
    have h922' := hmem prime92274421 (by decide) (by decide) h922
    obtain ⟨q, ⟨hq, hSrc, hge⟩, hu⟩ := unique_source922_cases hP E hm4 he4 hC h922'
    obtain ⟨hqPrime, hq2, hq11, hqd⟩ := hspec hq
    refine ⟨⟨q, ⟨hqPrime, hq2, hq11, hqd, hSrc, hge⟩, ?_⟩, ?_⟩
    · rintro r ⟨hrPrime, hr2, hr11, hrd, hrs, hrg⟩
      exact hu r ⟨hmem hrPrime hr2 hr11 hrd, hrs, hrg⟩
    · intro r hr hr2 hr11 hrd hrout
      exact Erdos1052Z11DivisorsAt10307263.further_ge_of_92274421 hP E
        (Finset.insert_subset h922' hC461) r (hmem hr hr2 hr11 hrd) hrout

end OMA.Erdos1052Z11SourcesAt46137211
