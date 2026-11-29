import Erdos1052Z11TwoMinimaWithout240283
import Erdos1052Z11Source117127Exists
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source30271

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private small_supported_dvd sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private two_dvd_succ from Erdos1052Z11UniqueSource862117
open private simple_supplier_exists from Erdos1052Z11Source117127Exists
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private cell smoothEnvelope smooth_source_cases from Erdos1052Z11SourceCutsAt82903

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem checked_period {q b bits period : ℕ} (hsize : period < 2 ^ bits)
    (h : squarePower q b bits period = 1) : (b : ZMod q) ^ period = 1 := by
  have hmod := (squarePower_modEq q b bits period hsize).symm
  rw [h] at hmod
  simpa only [Nat.cast_pow, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff (b ^ period) 1 q).mpr hmod

private theorem no_seed {q b j period : ℕ} (ht : Odd period)
    (hne : (1 : ZMod q) ≠ -1) (hperiod : (b : ZMod q) ^ period = 1) :
    ¬ q ∣ b ^ j + 1 := by
  intro hd
  have h0 := (ZMod.natCast_eq_zero_iff (b ^ j + 1) q).mpr hd
  have h1 : (b : ZMod q) ^ j + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h0
  have hpow := congrArg (fun x : ZMod q => x ^ period) (eq_neg_of_add_eq_zero_left h1)
  change ((b : ZMod q) ^ j) ^ period = (-1 : ZMod q) ^ period at hpow
  rw [← pow_mul, Nat.mul_comm j period, pow_mul, hperiod, one_pow, ht.neg_one_pow] at hpow
  exact hne hpow

private def coreEnvelope : ℕ := smoothEnvelope * 127 * 241

private def coreCell (c : ℕ) (witness : ℕ → ℕ) (exceptions : Finset ℕ) (k : ℕ) : Bool :=
  let p := (2 * c) * k - 1
  if 0 < k ∧ k ∣ coreEnvelope ∧ p ∉ exceptions then
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def witness30271 : ℕ → ℕ
  | 1 => 13
  | 2 => 3
  | 4 => 23
  | 8 => 3
  | 11 => 3
  | 16 => 11
  | 32 => 3
  | 44 => 3
  | 64 => 43
  | 88 => 5
  | 121 => 877
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 127 => 79
  | 241 => 1621
  | 254 => 3
  | _ => 0

private def witness1331923 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 29
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 13
  | 32 => 3
  | 44 => 3
  | 64 => 23
  | 88 => 19
  | 121 => 5
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 127 => 3167
  | 241 => 5
  | 254 => 3
  | _ => 0

/-- When 30271 is the least odd prime other than 11 of a successor,
the corresponding simple prime is 1331923 or at least 15498751. -/
theorem assigned_source30271_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 30271 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 30271 ≤ q) :
    p = 1331923 ∨ 15498751 ≤ p := by
  have h := smooth_source_cases (N := 256) (witness := witness30271) (exceptions := {1331923})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

/-- Lower bound for a source assigned to 1331923. -/
theorem assigned_source1331923_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1331923 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1331923 ≤ q) :
    681944575 ≤ p := by
  have h := smooth_source_cases (N := 256) (witness := witness1331923) (exceptions := ∅)
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.notMem_empty, false_or] using h

private theorem supported_cofactor {m e r p k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (hMin : ∀ p ∈ P, p ∉ core → 30271 ≤ p) (hp : p ∈ P)
    (hlo : 30271 ≤ r) (hd : r ∣ p + 1) (hne : ¬ r ∣ 30271 + 1)
    (hkpos : 0 < k) (hklt : k < 256) (hdk : k ∣ p + 1) : k ∣ coreEnvelope := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun _ hr hh => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hh))
  obtain ⟨F1, _, F3, _, _, _, _, F8⟩ := facts hP hK E
  have hout : p ∉ core := by
    intro hc
    have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have avoids {r s : ℕ} (hrp : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11)
      (hs : s ∈ core) (hsd : r ∣ s + 1) (hrd : r ∣ p + 1) : False :=
    hout (F3 r hrp hr2 (by simpa using hr11) p hp s (hC hs) hrd hsd ▸ hs)
  refine small_supported_dvd hkpos (hklt.trans (by decide)) (by decide) (by decide) (by decide) ?_
  intro q hqp hqk
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  by_cases hq11 : q = 11
  · exact Or.inr (Or.inl hq11)
  have hqd := hqk.trans hdk
  have hqP := F1 q hqp hq2 (by simpa using hq11) p hp hqd
  have hqle := Nat.le_of_dvd hkpos hqk
  have hqC : q ∈ core := by
    by_contra hn
    have hlarge := hMin q hqP hn
    omega
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
  rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hout (h3 p hp hqd ▸ (by decide : 5 ∈ core))).elim
  · exact (h5 p hp hqd).elim
  · exact (avoids hqp hq2 hq11 (by decide : 223 ∈ core) (by decide) hqd).elim
  · exact (avoids hqp hq2 hq11 (by decide : 61 ∈ core) (by decide) hqd).elim
  · have eq := F3 43 hqp hq2 (by decide) p hp 30271 h30271 hqd (by decide)
    exact (hne (eq ▸ hd)).elim
  · exact (F8 61 hqp hq2 (by decide) (sixty_one_dvd_eleven_pow_add_one he) p hp hqd).elim
  · decide +kernel
  · exact (avoids hqp hq2 hq11 (by decide : 1783 ∈ core) (by decide) hqd).elim
  · decide +kernel
  all_goals omega

private theorem exclude_cell {m e q p : ℕ} {P : Finset ℕ}
    {witness : ℕ → ℕ} {exceptions : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (hMin : ∀ p ∈ P, p ∉ core → 30271 ≤ p) (hp : p ∈ P) (hlo : 30271 ≤ q)
    (hcop : Nat.Coprime 2 q) (hd : q ∣ p + 1) (hne : ¬ q ∣ 30271 + 1)
    (hsmall : p < (2 * q) * 256 - 1) (hExc : p ∉ exceptions)
    (checked : (List.range 256).all (coreCell q witness exceptions) = true) : False := by
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd
    (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
  have hkpos : 0 < k := by
    by_contra! h
    have eq : k = 0 := by omega
    simp [eq] at hk
  have hklt : k < 256 := by
    by_contra! hn
    have le := Nat.mul_le_mul_left (2 * q) hn
    omega
  have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
  have hsupport := supported_cofactor hP E hm he hC h30271 hMin hp hlo hd hne hkpos hklt hdk
  have hrow := List.all_eq_true.mp checked k (List.mem_range.mpr hklt)
  have hpeq : (2 * q) * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  have hcond := And.intro hkpos (And.intro hsupport hExc)
  have hfactor : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [coreCell, hpeq, if_pos hcond] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1

/-- In the 1783 branch with least extra 30271, its unique simple source
is either 1331923 or at least 15498751. -/
theorem source_30271 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (hq : 30271 ∈ P)
    (hMin : ∀ p ∈ P, p ∉ core → 30271 ≤ p) :
    ∃! p : ℕ, p ∈ P ∧ 30271 ∣ p + 1 ∧ (p = 1331923 ∨ 15498751 ≤ p) := by
  have h2seed : ¬ 30271 ∣ 2 ^ m + 1 :=
    no_seed (period := 15135) (by decide) (by decide)
      (checked_period (bits := 14) (by decide) (by decide))
  have h11seed : ¬ 30271 ∣ 11 ^ e + 1 := by
    have heq : e = 2 * (e / 2) := by omega
    rw [heq, pow_mul]
    exact no_seed (period := 15135) (by decide) (by decide)
      (checked_period (bits := 14) (by decide) (by decide))
  have hprime := (hP _ hq).1
  obtain ⟨p, hp, hd⟩ := simple_supplier_exists hprime hq h2seed h11seed E
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun _ hr hh => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hh))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  refine ⟨p, ⟨hp, hd, ?_⟩, fun r hr =>
    F3 30271 hprime (by decide) (by decide) r hr.1 p hp hr.2.1 hd⟩
  by_contra! hbad
  exact exclude_cell (witness := witness30271) (exceptions := {1331923})
    hP E hm he hC hq hMin hp le_rfl (by decide) hd (by decide) hbad.2
    (by simpa using hbad.1) (by decide +kernel)

/-- If 1331923 occurs after 30271, its unique simple source is at least 681944575. -/
theorem source_1331923 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (h30271 : 30271 ∈ P) (hq : 1331923 ∈ P)
    (hMin : ∀ p ∈ P, p ∉ core → 30271 ≤ p) :
    ∃! p : ℕ, p ∈ P ∧ 1331923 ∣ p + 1 ∧ 681944575 ≤ p := by
  have h2seed : ¬ 1331923 ∣ 2 ^ m + 1 := by
    have hEq : m = 2 * (m / 2) := by omega
    rw [hEq, pow_mul]
    exact no_seed (period := 665961) (by decide) (by decide)
      (checked_period (bits := 20) (by decide) (by decide))
  have h11seed : ¬ 1331923 ∣ 11 ^ e + 1 := by
    have hEq : e = 2 * (e / 2) := by omega
    rw [hEq, pow_mul]
    exact no_seed (period := 665961) (by decide) (by decide)
      (checked_period (bits := 20) (by decide) (by decide))
  have hprime := (hP _ hq).1
  obtain ⟨p, hp, hd⟩ := simple_supplier_exists hprime hq h2seed h11seed E
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun _ hr hh => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hh))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  refine ⟨p, ⟨hp, hd, ?_⟩, fun r hr =>
    F3 1331923 hprime (by decide) (by decide) r hr.1 p hp hr.2.1 hd⟩
  by_contra! hsmall
  exact exclude_cell (witness := witness1331923) (exceptions := ∅)
    hP E hm he hC h30271 hMin hp (by decide) (by decide) hd (by decide)
    hsmall (by simp) (by decide +kernel)

end OMA.Erdos1052Z11Source30271
