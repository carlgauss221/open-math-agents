import Erdos1052Z11SourcesWith9811
import Erdos1052Z11Source117127Exists
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source1048447With9811

open scoped BigOperators
open OMA.Erdos1052Z11CutoffWith9811 (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private small_supported_dvd from Erdos1052Z11Branch223Support
open private two_dvd_succ from Erdos1052Z11UniqueSource862117
open private simple_supplier_exists from Erdos1052Z11Source117127Exists
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem checked_period {b : ℕ}
    (h : squarePower 1048447 b 19 524223 = 1) : (b : ZMod 1048447) ^ 524223 = 1 := by
  have hmod := (squarePower_modEq 1048447 b 19 524223 (by decide)).symm
  rw [h] at hmod
  simpa only [Nat.cast_pow, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff (b ^ 524223) 1 1048447).mpr hmod

private theorem no_seeds {b j : ℕ}
    (hperiod : (b : ZMod 1048447) ^ 524223 = 1) : ¬ 1048447 ∣ b ^ j + 1 := by
  intro hd
  have h0 := (ZMod.natCast_eq_zero_iff (b ^ j + 1) 1048447).mpr hd
  have h1 : (b : ZMod 1048447) ^ j + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h0
  have hpow := congrArg (fun x : ZMod 1048447 => x ^ (524223 : ℕ))
    (eq_neg_of_add_eq_zero_left h1)
  change ((b : ZMod 1048447) ^ j) ^ 524223 = (-1 : ZMod 1048447) ^ 524223 at hpow
  have ht : Odd (524223 : ℕ) := by decide
  rw [← pow_mul, Nat.mul_comm j 524223, pow_mul, hperiod, one_pow, ht.neg_one_pow] at hpow
  exact (by decide : (1 : ZMod 1048447) ≠ -1) hpow

private def witness : ℕ → ℕ
  | 2 => 3
  | 4 => 5
  | 8 => 3
  | 11 => 3
  | 16 => 29
  | _ => 0

private def envelope : ℕ := 2 ^ 10 * 11 ^ 3

private def checkedRow (k : ℕ) : Bool :=
  if 0 < k ∧ k ∣ envelope ∧ k ≠ 1 then
    let p := 2096894 * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked : (List.range 22).all checkedRow = true := by decide +kernel

/-- The unique simple source of 1048447 is 2096893 or at least 46131667
in the 9811 branch whose least additional simple prime is 493567. -/
theorem source_1048447 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hminimum : ∀ p ∈ P, p ∉ core → 493567 ≤ p) (hq : 1048447 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 1048447 ∣ p + 1 ∧ (p = 2096893 ∨ 46131667 ≤ p) := by
  have hprime := (hP 1048447 hq).1
  have hmseed : ¬ 1048447 ∣ 2 ^ m + 1 :=
    no_seeds (checked_period (by decide))
  have heseed : ¬ 1048447 ∣ 11 ^ e + 1 := by
    rw [show e = 2 * (e / 2) by omega, pow_mul]
    exact no_seeds (b := 121) (checked_period (by decide))
  obtain ⟨p, hp, hd⟩ := simple_supplier_exists hprime hq hmseed heseed E
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun _ hr hh => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hh))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  refine ⟨p, ⟨hp, hd, ?_⟩, fun r hr =>
    F3 1048447 hprime (by decide) (by decide) r hr.1 p hp hr.2.1 hd⟩
  by_cases hbig : 46131667 ≤ p
  · exact Or.inr hbig
  left
  have hlo : p < 46131667 := Nat.lt_of_not_ge hbig
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 1048447)
    (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
  change p + 1 = 2096894 * k at hk
  have hkpos : 0 < k := by omega
  have hklt : k < 22 := by omega
  have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
  have hOut : p ∉ core := by
    intro hc
    have hl := Nat.le_of_dvd (Nat.succ_pos p) hd
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have hkEnv : k ∣ envelope := by
    refine small_supported_dvd hkpos (hklt.trans (by decide)) (by decide) (by decide) (by decide) ?_
    intro r hrp hrk
    by_cases hr2 : r = 2
    · exact Or.inl hr2
    by_cases hr11 : r = 11
    · exact Or.inr (Or.inl hr11)
    have hrd := hrk.trans hdk
    have hrP := F1 r hrp hr2 (by simpa using hr11) p hp hrd
    have hrle := Nat.le_of_dvd hkpos hrk
    have hrC : r ∈ core := by
      by_contra hrout
      have hlarge := hminimum r hrP hrout
      omega
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hrC
    rcases hrC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact (hOut (h3 p hp hrd ▸ (by decide : 5 ∈ core))).elim
    · exact (h5 p hp hrd).elim
    · have heq := F3 7 hrp hr2 (by decide) p hp 223 (hC (by decide)) hrd (by decide)
      exact (hOut (heq ▸ (by decide : 223 ∈ core))).elim
    all_goals omega
  by_contra hne
  have hkn : k ≠ 1 := by
    intro h
    subst k
    exact hne (by omega)
  have hr := List.all_eq_true.mp checked k (List.mem_range.mpr hklt)
  have heq : 2096894 * k - 1 = p := by omega
  have hw : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [checkedRow, if_pos (And.intro hkpos (And.intro hkEnv hkn)), heq] using hr)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 (hP p hp).1

end OMA.Erdos1052Z11Source1048447With9811
