import Erdos1052Z11SourceCutsAt82903

namespace OMA.Erdos1052Z11AssignedSourcesAt119002003

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def cell (c N : ℕ) (exceptions : Finset ℕ) (witness : ℕ → ℕ) (a b : ℕ) : Bool :=
  let k := 2 ^ a * 11 ^ b
  let p := 2 * c * k - 1
  if k < N ∧ p ∉ exceptions then
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem smooth_source_cases {c N p : ℕ} {exceptions : Finset ℕ} {witness : ℕ → ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcop : Nat.Coprime 2 c)
    (hd : c ∣ p + 1) (hNc : N ≤ c) (hN : N ≤ 32768)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q)
    (certificate : ∀ (a : Fin 15) (b : Fin 5), cell c N exceptions witness a b = true) :
    p ∈ exceptions ∨ 2 * c * N - 1 ≤ p := by
  by_cases hlo : 2 * c * N - 1 ≤ p
  · exact Or.inr hlo
  left
  by_contra hExc
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hd2 hd
  have hkPos : 0 < k := by
    by_contra! hh
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
  have hkLt : k < N := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (2 * c) h
    omega
  have hdK : k ∣ p + 1 := ⟨2 * c, hk.trans (Nat.mul_comm (2 * c) k)⟩
  have hSupport (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqk : q ∣ k) : q = 11 := by
    by_contra hq11
    have hqHi := ((Nat.le_of_dvd hkPos hqk).trans_lt hkLt).trans_le hNc
    exact (not_lt_of_ge (hmin q hq hq2 (by simpa using hq11) (hqk.trans hdK))) hqHi
  obtain ⟨a, b, hab⟩ := two_pow_mul_pow_of_odd_primes_eq hkPos.ne' hSupport
  have ha : a < 15 := by
    by_contra! h
    have hpowa := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hle : 2 ^ a ≤ k := by
      rw [hab]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (not_le_of_gt (hkLt.trans_le hN)) (hpowa.trans hle)
  have hb : b < 5 := by
    by_contra! h
    have hpowb := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    have hle : 11 ^ b ≤ k := by
      rw [hab]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    exact (not_le_of_gt (hkLt.trans_le hN)) ((by decide : 32768 ≤ 11 ^ 5).trans (hpowb.trans hle))
  have hCell := certificate ⟨a, ha⟩ ⟨b, hb⟩
  have heq : 2 * c * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  have hcond : k < N ∧ p ∉ exceptions := ⟨hkLt, hExc⟩
  have hfactor : 1 < witness k ∧ witness k < p ∧ witness k ∣ p := by
    change cell c N exceptions witness a b = true at hCell
    exact of_decide_eq_true (by simpa only [cell, ← hab, heq, if_pos hcond] using hCell)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 hp

private def witness228223 : ℕ → ℕ
  | 1 => 5
  | 4 => 17
  | 16 => 5
  | 22 => 13
  | 88 => 139
  | 121 => 5
  | 256 => 5
  | 352 => 7
  | 484 => 1091
  | 1024 => 7
  | 1408 => 59
  | 1936 => 5
  | 2662 => 7
  | 4096 => 5
  | 5632 => 37
  | 7744 => 7
  | 10648 => 1409
  | 14641 => 5
  | 16384 => 31
  | 22528 => 7
  | 30976 => 5
  | _ => 3

/-- Exhaust the cofactors below 32768 for a source assigned to 228223. -/
theorem assigned_source228223_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 228223 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 228223 ≤ q) :
    p = 29212543 ∨ 14956822527 ≤ p := by
  have h := smooth_source_cases (N := 32768) (witness := witness228223)
    (exceptions := {29212543}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness1048573 : ℕ → ℕ
  | 1 => 5
  | 4 => 7
  | 16 => 5
  | 64 => 13
  | 88 => 7
  | 121 => 5
  | 256 => 5
  | 352 => 19
  | 484 => 197
  | 1408 => 307
  | 1936 => 5
  | 2662 => 139
  | 4096 => 5
  | 5632 => 7
  | 7744 => 97
  | 10648 => 37
  | 14641 => 5
  | 16384 => 7
  | 22528 => 13
  | 30976 => 5
  | _ => 3

/-- Exhaust the cofactors below 32768 for a source assigned to 1048573. -/
theorem assigned_source1048573_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1048573 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1048573 ≤ q) :
    p = 46137211 ∨ p = 2147477503 ∨ 68719280127 ≤ p := by
  have h := smooth_source_cases (N := 32768) (witness := witness1048573)
    (exceptions := {46137211, 2147477503}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

private def witness2147477503 : ℕ → ℕ
  | 1 => 5
  | 4 => 29
  | 16 => 5
  | 22 => 80513
  | _ => 3

/-- Exhaust the cofactors below 64 for a source assigned to 2147477503. -/
theorem assigned_source2147477503_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2147477503 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2147477503 ≤ q) :
    274877120383 ≤ p := by
  have h := smooth_source_cases (N := 64) (witness := witness2147477503)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness2147483647 : ℕ → ℕ
  | 1 => 9241
  | 4 => 5
  | 16 => 17
  | 22 => 71719
  | _ => 3

/-- Exhaust the cofactors below 64 for a source assigned to 2147483647. -/
theorem assigned_source2147483647_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2147483647 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2147483647 ≤ q) :
    274877906815 ≤ p := by
  have h := smooth_source_cases (N := 64) (witness := witness2147483647)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11AssignedSourcesAt119002003
