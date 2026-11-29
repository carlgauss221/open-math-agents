import Erdos1052Z11SourcesWith9811
import Erdos1052Z11Source117127Exists
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source493567With9811

open scoped BigOperators
open OMA.Erdos1052Z11CutoffWith9811 (core additional_ge_92300_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private small_supported_dvd sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private two_dvd_succ from Erdos1052Z11UniqueSource862117
open private simple_supplier_exists from Erdos1052Z11Source117127Exists
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem checked_period {b : ℕ}
    (h : squarePower 493567 b 18 246783 = 1) : (b : ZMod 493567) ^ 246783 = 1 := by
  have hmod := (squarePower_modEq 493567 b 18 246783 (by decide)).symm
  rw [h] at hmod
  simpa only [Nat.cast_pow, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff (b ^ 246783) 1 493567).mpr hmod

private theorem no_seeds {b j : ℕ}
    (hperiod : (b : ZMod 493567) ^ 246783 = 1) : ¬ 493567 ∣ b ^ j + 1 := by
  intro hd
  have h0 := (ZMod.natCast_eq_zero_iff (b ^ j + 1) 493567).mpr hd
  have h1 : (b : ZMod 493567) ^ j + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h0
  have hpow := congrArg (fun x : ZMod 493567 => x ^ (246783 : ℕ))
    (eq_neg_of_add_eq_zero_left h1)
  change ((b : ZMod 493567) ^ j) ^ 246783 = (-1 : ZMod 493567) ^ 246783 at hpow
  have ht : Odd (246783 : ℕ) := by decide
  rw [← pow_mul, Nat.mul_comm j 246783, pow_mul, hperiod, one_pow, ht.neg_one_pow] at hpow
  exact (by decide : (1 : ZMod 493567) ≠ -1) hpow

private def envelope : ℕ := 2 ^ 10 * 11 ^ 3

private def witness : ℕ → ℕ
  | 1 => 7
  | 2 => 3
  | 4 => 5
  | 8 => 3
  | 11 => 3
  | 16 => 41
  | 22 => 7
  | 32 => 3
  | 44 => 3
  | 64 => 5
  | 88 => 19
  | 121 => 5501
  | _ => 0

private def row (k : ℕ) : Bool :=
  if 0 < k ∧ k ∣ envelope then
    let p := 987134 * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked : (List.range 127).all row = true := by decide +kernel

/-- In the 9811 core, if 493567 occurs, its simple source is unique
and is at least 125366017. -/
theorem source_493567 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (hq : 493567 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 493567 ∣ p + 1 ∧ 125366017 ≤ p := by
  have hprime := (hP 493567 hq).1
  obtain ⟨p, hp, hd⟩ := simple_supplier_exists hprime hq
    (no_seeds (checked_period (by decide))) (no_seeds (checked_period (by decide))) E
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun _ hr hh => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hh))
  obtain ⟨F1, _, F3, _, _, _, _, F8⟩ := facts hP hK E
  refine ⟨p, ⟨hp, hd, ?_⟩, fun r hr =>
    F3 493567 hprime (by decide) (by decide) r hr.1 p hp hr.2.1 hd⟩
  by_contra! hb
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 493567)
    (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
  change p + 1 = 987134 * k at hk
  have hkpos : 0 < k := by omega
  have hklt : k < 127 := by omega
  have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
  have hOut : p ∉ core := by
    intro hc
    have hl := Nat.le_of_dvd (Nat.succ_pos p) hd
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have avoids {r s : ℕ} (hrp : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11)
      (hs : s ∈ core) (hsd : r ∣ s + 1) (hrd : r ∣ p + 1) : False :=
    hOut (F3 r hrp hr2 (by simpa using hr11) p hp s (hC hs) hrd hsd ▸ hs)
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
      have hlarge := additional_ge_92300_of_balance hP E hC hrP hrout
      omega
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hrC
    rcases hrC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact (hOut (h3 p hp hrd ▸ (by decide : 5 ∈ core))).elim
    · exact (h5 p hp hrd).elim
    · exact (avoids hrp hr2 hr11 (by decide : 223 ∈ core) (by decide) hrd).elim
    · exact (avoids hrp hr2 hr11 (by decide : 61 ∈ core) (by decide) hrd).elim
    · exact (avoids hrp hr2 hr11 (by decide : 5503 ∈ core) (by decide) hrd).elim
    · exact (F8 61 hrp hr2 (by decide) (sixty_one_dvd_eleven_pow_add_one he) p hp hrd).elim
    all_goals omega
  have hr := List.all_eq_true.mp checked k (List.mem_range.mpr hklt)
  have heq : 987134 * k - 1 = p := by omega
  have hw : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [row, if_pos (And.intro hkpos hkEnv), heq] using hr)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 (hP p hp).1

end OMA.Erdos1052Z11Source493567With9811
