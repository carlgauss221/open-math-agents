import Erdos1052Z11SmallPrimesAfter228223And524287
import Erdos1052Z11Source1048573
import Erdos1052Z11Source127Without1783
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source1048573After228223

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.Erdos1052Z11SecondWith30271 (extendedCore)
open OMA.Erdos1052Z11SmallPrimesAfter228223And524287 (enlargedCore)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private supported_dvd from Erdos1052Z11Source127Without1783
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private source_exists_unique from Erdos1052Z11Source1048573

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

private def envelope : ℕ := 2 ^ 11 * 11 ^ 3 * 127 * 241 * 1933

private def witness : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 32 => 3
  | 44 => 3
  | 64 => 13
  | 88 => 7
  | 121 => 5
  | 127 => 131
  | 128 => 3
  | 176 => 3
  | 241 => 5
  | 242 => 3
  | 254 => 3
  | 256 => 5
  | 352 => 19
  | 482 => 3
  | 484 => 197
  | 508 => 7
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | 1016 => 3
  | 1331 => 3
  | 1397 => 3
  | 1408 => 307
  | 1928 => 3
  | 1933 => 11
  | 1936 => 5
  | 2032 => 11
  | 2048 => 3
  | 2651 => 3
  | 2662 => 139
  | _ => 0

private def row (k : ℕ) : Bool :=
  if 0 < k ∧ k < 2663 ∧ k ∣ envelope ∧ k ≠ 22 ∧ k ≠ 964 ∧ k ≠ 1024 then
    let p := 2097146 * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def block (j : ℕ) : Bool := (List.range 256).all (fun k => row (256 * j + k))

private theorem checked_block (j : Fin 11) : block j = true := by
  fin_cases j <;> decide +kernel

private theorem checked_row {k : ℕ} (hk : k < 2663) : row k = true := by
  have hj : k / 256 < 11 := by omega
  have hd := List.all_eq_true.mp (checked_block ⟨k / 256, hj⟩) (k % 256)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [Nat.div_add_mod] using hd

/-- All simple sources of 1048573 in the enlarged 228223 and 524287 core
are one of three explicit primes or at least 5584699797. The middle source
also supplies 241. -/
theorem source_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : enlargedCore ⊆ P)
    (hMin : ∀ r ∈ P, r ∉ extendedCore → 228223 ≤ r)
    (hp : p ∈ P) (hd : 1048573 ∣ p + 1) :
    p = 46137211 ∨ (p = 2021648743 ∧ 241 ∣ p + 1) ∨ p = 2147477503 ∨ 5584699797 ≤ p := by
  by_cases hhi : p < 5584699797
  · have hOut : p ∉ enlargedCore := by
      intro hc
      simp only [enlargedCore, extendedCore, core, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> norm_num at hd
    obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2 (by decide : Nat.Coprime 2 1048573) hd
    change p + 1 = 2097146 * k at hk
    have hk0 : 0 < k := by omega
    have hkHi : k < 2663 := by omega
    have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
    have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
      fun _ hq hqd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
    obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
    obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
    have hEnv : k ∣ envelope := by
      refine supported_dvd hk0 hkHi (by decide) (by decide) (by decide) ?_
      intro q hqp hq2 hq11 hqk
      have hqd := hqk.trans hdk
      have hqP := F1 q hqp hq2 (by simpa using hq11) p hp hqd
      have hqle := Nat.le_of_dvd hk0 hqk
      have hqC : q ∈ extendedCore := by
        by_contra hqOut
        have hqMin := hMin q hqP hqOut
        omega
      have avoids (r : ℕ) (hr : r ∈ enlargedCore) (hdr : q ∣ r + 1) : False :=
        hOut (F3 q hqp hq2 (by simpa using hq11) p hp r (hC hr) hqd hdr ▸ hr)
      refine ⟨?_, fun hsq => F6 q hqp hq2 (by simpa using hq11) p hp (hsq.trans hdk)⟩
      simp only [extendedCore, core, Finset.mem_insert, Finset.mem_singleton] at hqC
      rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      · omega
      · exact (hOut (h3 p hp hqd ▸ (by decide : 5 ∈ enlargedCore))).elim
      · exact (h5 p hp hqd).elim
      · exact (avoids 223 (by decide) (by decide)).elim
      · exact (avoids 61 (by decide) (by decide)).elim
      · exact (avoids 30271 (by decide) (by decide)).elim
      · exact (F8 61 hqp hq2 (by decide) (sixty_one_dvd_eleven_pow_add_one he) p hp hqd).elim
      · decide
      · exact (avoids 1783 (by decide) (by decide)).elim
      · decide
      · exact (avoids 1933 (by decide) (by decide)).elim
      · exact (avoids 228223 (by decide) (by decide)).elim
      · decide
    by_cases hk22 : k = 22
    · exact Or.inl (by omega)
    by_cases hk964 : k = 964
    · have hpEq : p = 2021648743 := by omega
      exact Or.inr (Or.inl ⟨hpEq, hpEq.symm ▸ (by decide : 241 ∣ 2021648743 + 1)⟩)
    by_cases hk1024 : k = 1024
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    have hrow := checked_row hkHi
    have hcond : 0 < k ∧ k < 2663 ∧ k ∣ envelope ∧ k ≠ 22 ∧ k ≠ 964 ∧ k ≠ 1024 :=
      ⟨hk0, hkHi, hEnv, hk22, hk964, hk1024⟩
    have hpeq : 2097146 * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
    have hfac : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
      of_decide_eq_true (by simpa only [row, if_pos hcond, hpeq] using hrow)
    exact (Nat.not_prime_of_dvd_of_lt hfac.2.2 hfac.1 hfac.2.1 (hP p hp).1).elim
  · exact Or.inr (Or.inr (Or.inr (Nat.le_of_not_gt hhi)))

/-- When 1048573 appears in this branch it has a unique simple source,
with the alternatives certified by the cofactor sieve. -/
theorem unique_source {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm : m % 4 = 2) (he : e % 4 = 2) (h13 : 13 ∉ P)
    (hC : enlargedCore ⊆ P) (hq : 1048573 ∈ P)
    (hMin : ∀ r ∈ P, r ∉ extendedCore → 228223 ≤ r) :
    ∃! p : ℕ, p ∈ P ∧ 1048573 ∣ p + 1 ∧
      (p = 46137211 ∨ (p = 2021648743 ∧ 241 ∣ p + 1) ∨ p = 2147477503 ∨ 5584699797 ≤ p) := by
  obtain ⟨p, hp, hunique⟩ := source_exists_unique hP hm E h13 hq
  exact ⟨p, ⟨hp.1, hp.2, source_cases_of_balance hP E hm he hC hMin hp.1 hp.2⟩,
    fun r hr => hunique r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z11Source1048573After228223
