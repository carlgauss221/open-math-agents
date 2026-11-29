import Erdos1052Z11NextUpperAfter10307263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DeepAssignedSourcesAfter10307263

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def witness228223 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 17
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 13
  | 32 => 3
  | 44 => 3
  | 88 => 139
  | 121 => 5
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 256 => 5
  | 352 => 7
  | 484 => 1091
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | 1024 => 7
  | 1331 => 3
  | 1408 => 59
  | 1936 => 5
  | 2048 => 3
  | 2662 => 7
  | _ => 0

/-- Exhaust the cofactors below 2663 for the source assigned to 228223. -/
theorem assigned_source228223_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 228223 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 228223 ≤ q) :
    p = 29212543 ∨ 1215515697 ≤ p := by
  have h := smooth_source_cases (N := 2663) (witness := witness228223) (exceptions := {29212543})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

private def witness2704591 : ℕ → ℕ
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 11
  | 32 => 3
  | 44 => 3
  | 64 => 13
  | 88 => 5
  | 121 => 223
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 256 => 7
  | 352 => 67
  | _ => 0

/-- Exhaust the cofactors below 484 for the source assigned to 2704591. -/
theorem assigned_source2704591_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2704591 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2704591 ≤ q) :
    p = 5409181 ∨ p = 119002003 ∨ 2618044087 ≤ p := by
  have h := smooth_source_cases (N := 484) (witness := witness2704591) (exceptions := {5409181, 119002003})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

private def cell (p : ℕ) : Bool :=
  if 253755392 ≤ p ∧ p < 348372991 then
    decide (3 < p ∧ 3 ∣ p)
  else true

private def row (a : ℕ) : Bool := (List.range 5).all fun b => cell (3866 * (2 ^ a * 11 ^ b) - 1)

private theorem checked (a : Fin 17) : row a = true := by
  fin_cases a <;> decide +kernel

/-- If all further simple primes are large, the source assigned to 1933
starts at 348372991. The only cofactor in the intervening interval gives a multiple of three. -/
theorem assigned_source1933_ge_of_far {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreWith103 ⊆ P) (hFar : ∀ p ∈ P, p ∉ coreWith103 → 253755392 ≤ p)
    (hp : p ∈ P) (hd : 1933 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1933 ≤ q) :
    348372991 ≤ p := by
  by_contra! hHi
  have hNoCore : ∀ q ∈ coreWith103, ¬ 1933 ∣ q + 1 := by decide
  have hLo := hFar p hp (fun h => hNoCore p h hd)
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP (supported_eleven (e := e)) E
  have hd2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 1933) hd2 hd
  change p + 1 = 3866 * k at hk
  have hkPos : 0 < k := Nat.pos_of_ne_zero (fun hk0 =>
    Nat.succ_ne_zero p (hk.trans (by simp [hk0])))
  have hkHi : k < 90112 := by
    by_contra! h
    have hprod : 348372992 ≤ 3866 * k := Nat.mul_le_mul_left 3866 h
    rw [← hk] at hprod
    exact (not_le_of_gt hHi) (Nat.le_of_succ_le_succ hprod)
  have hkD : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
  have hSupport (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqk : q ∣ k) : q = 11 := by
    by_contra hq11
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqLo := hmin q hq hq2 (by simpa using hq11) hqd
    have hqHi := (Nat.le_of_dvd hkPos hqk).trans_lt hkHi
    have hqC : q ∈ coreWith103 := by
      by_contra hout
      exact (not_lt_of_ge (hFar q hqP hout)) (hqHi.trans (by decide))
    have hPoss : ∀ q ∈ coreWith103, 1933 ≤ q → q < 90112 →
        q = 1933 ∨ q = 30271 := by decide
    rcases hPoss q hqC hqLo hqHi with rfl | rfl
    · obtain ⟨t, ht⟩ := hqk
      exact F6 1933 (by decide) (by decide) (by decide) p hp
        ⟨2 * t, by rw [hk, ht]; ring⟩
    · have heq := F3 30271 (by norm_num) (by decide) (by decide) p hp 1331923
        (hC (by decide)) hqd (by decide)
      exact (by decide : ¬ 1933 ∣ 1331923 + 1) (heq ▸ hd)
  obtain ⟨a, b, hform⟩ := two_pow_mul_pow_of_odd_primes_eq hkPos.ne' hSupport
  have ha : a < 17 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hle : 2 ^ a ≤ k := by
      rw [hform]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (not_le_of_gt hkHi) ((by decide : 90112 ≤ 2 ^ 17).trans (hpow.trans hle))
  have hb : b < 5 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    have hle : 11 ^ b ≤ k := by
      rw [hform]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    exact (not_le_of_gt hkHi) ((by decide : 90112 ≤ 11 ^ 5).trans (hpow.trans hle))
  have hr := checked ⟨a, ha⟩
  unfold row at hr
  have hcell := List.all_eq_true.mp hr b (List.mem_range.mpr hb)
  change cell (3866 * (2 ^ a * 11 ^ b) - 1) = true at hcell
  rw [← hform, ← hk, Nat.add_sub_cancel] at hcell
  have hfac : 3 < p ∧ 3 ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos (And.intro hLo hHi)] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hfac.2 (by decide) hfac.1 (hP p hp).1

end OMA.Erdos1052Z11DeepAssignedSourcesAfter10307263
