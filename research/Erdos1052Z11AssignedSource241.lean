import Erdos1052Z11Branch223Support
import Erdos1052Z11At166237Bounds

namespace OMA.Erdos1052Z11AssignedSource241

open scoped BigOperators
open OMA.Erdos1052Z11Branch223Sieve
  (branchCore branch223_cutoffs_of_balance successorEnvelope successor_dvd_envelope_of_supported)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def witness : ℕ → ℕ
  | 1 => 13
  | 2 => 3
  | 4 => 41
  | 8 => 3
  | 11 => 3
  | 16 => 11
  | 22 => 23
  | 32 => 3
  | 44 => 3
  | 64 => 109
  | 88 => 5
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 256 => 163
  | 352 => 13
  | 484 => 79
  | 512 => 3
  | 704 => 3
  | 967 => 89
  | 968 => 3
  | _ => 0

private def cell (k : ℕ) : Bool :=
  let p := 482 * k - 1
  let d := witness k
  if k ∣ successorEnvelope ∧ ¬ 43 ∣ k ∧ ¬ 127 ∣ k ∧ ¬ 223 ∣ k ∧ ¬ 241 ∣ k ∧
      2 ≤ p ∧ p ≠ 58321 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked : (List.range 1024).all cell = true := by decide +kernel

private theorem sieve {p k : ℕ} (hp : p.Prime) (he : p + 1 = 482 * k) (hk : k < 1024)
    (hd : k ∣ successorEnvelope) (h43 : ¬ 43 ∣ k) (h127 : ¬ 127 ∣ k)
    (h223 : ¬ 223 ∣ k) (h241 : ¬ 241 ∣ k) : p = 58321 := by
  by_contra hne
  have hpeq : 482 * k - 1 = p := by omega
  have hcell := List.all_eq_true.mp checked k (List.mem_range.mpr hk)
  have hcond : k ∣ successorEnvelope ∧ ¬ 43 ∣ k ∧ ¬ 127 ∣ k ∧ ¬ 223 ∣ k ∧ ¬ 241 ∣ k ∧
      2 ≤ 482 * k - 1 ∧ 482 * k - 1 ≠ 58321 :=
    ⟨hd, h43, h127, h223, h241, hpeq.symm ▸ hp.two_le, hpeq.symm ▸ hne⟩
  have hw := of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 (hpeq.symm ▸ hp)

/-- The two ranges for a simple source assigned to the prime 241. -/
theorem source241_assigned_cases {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : m % 4 = 2) (he : e % 4 = 2) (h223 : 223 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hp : p ∈ P) (hd : 241 ∣ p + 1)
    (hmins : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 241 ≤ q) :
    p = 58321 ∨ 493567 ≤ p := by
  by_cases hlarge : 493567 ≤ p
  · exact Or.inr hlarge
  left
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, _, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2 (by decide) hd
  have hk' : p + 1 = 482 * k := hk
  have hsmall : k < 1024 := by omega
  have hkpos : 0 < k := by omega
  have hkd : k ∣ p + 1 := ⟨482, by omega⟩
  have hno {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hqlt : q < 241) : ¬ q ∣ k :=
    fun hqk => (not_le_of_gt hqlt) (hmins q hq hq2 hq11 (hqk.trans hkd))
  have h241k : ¬ 241 ∣ k := by
    rintro ⟨a, ha⟩
    exact F6 241 (by norm_num) (by decide) (by decide) p hp ⟨2 * a, by omega⟩
  refine sieve (hP p hp).1 hk' hsmall ?_
    (hno (by norm_num) (by decide) (by decide) (by decide))
    (hno (by norm_num) (by decide) (by decide) (by decide))
    (hno (by norm_num) (by decide) (by decide) (by decide)) h241k
  apply successor_dvd_envelope_of_supported hkpos (by omega)
  intro q hq hqk
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  by_cases hq11 : q = 11
  · exact Or.inr (Or.inl hq11)
  have hqd := hqk.trans hkd
  have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
  have hqC : q ∈ branchCore := by
    by_contra hne
    have hlo := (branch223_cutoffs_of_balance hP hm he h223 E).1 q hqP hne
    have := Nat.le_of_dvd hkpos hqk
    omega
  have hge := hmins q hq hq2 hq11 hqd
  simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at hqC
  omega

/-- The absence of 58321 increases the lower bound for the weight at 241. -/
theorem source241_assigned_ge {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : m % 4 = 2) (he : e % 4 = 2) (h223 : 223 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hno58321 : 58321 ∉ P) (hp : p ∈ P) (hd : 241 ∣ p + 1)
    (hmins : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 241 ≤ q) :
    493567 ≤ p :=
  (source241_assigned_cases hP hm he h223 E hp hd hmins).resolve_left fun eq =>
    hno58321 (eq ▸ hp)

/-- The lower bound can also be applied directly to a simple prime of n. -/
theorem source241_assigned_ge_of_divides {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (h223 : 223 ∣ n) (hno58321 : ¬ 58321 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hpn : p ∣ n) (hd : 241 ∣ p + 1)
    (hmins : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 241 ≤ q) :
    493567 ≤ p := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  have hmem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hd : q ∣ n) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hd, h.2.ne'⟩⟩,
      by simpa using hq11⟩
  have hno : 58321 ∉ P := fun ht =>
    hno58321 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1))
  exact source241_assigned_ge hP hm he (hmem (by norm_num) (by decide) (by decide) h223)
    E hno (hmem hp hp2 hp11 hpn) hd hmins

end OMA.Erdos1052Z11AssignedSource241
