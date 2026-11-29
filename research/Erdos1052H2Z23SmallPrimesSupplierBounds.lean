import Erdos1052H2Z23After1685503

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private def core622 : Finset ℕ := insert 6229471 (insert 1685503 extendedCore)
private def assignedOddFactors : Finset ℕ := {3, 7, 13, 103, 367}
private def knownSuppliers : Finset ℕ := {5, 13, 103, 823, 733}

private def supplierTarget : Fin 3 → ℕ := ![16777183, 17328127, 25745371]
private def supplierCutoff : Fin 3 → ℕ := ![17750259613, 8872001023, 823851871]

-- Record proper divisors for the possible suppliers below the stated cutoffs.
private def rowDivisors (a i : ℕ) : Array ℕ :=
  match a, i with
  | 0, 1 => #[5, 3]
  | 0, 2 => #[3, 5]
  | 0, 3 => #[19, 3]
  | 0, 4 => #[3, 29]
  | 0, 5 => #[5, 3]
  | 0, 6 => #[3]
  | 0, 7 => #[17]
  | 0, 8 => #[3]
  | 0, 9 => #[5]
  | 0, 10 => #[3]
  | 1, 1 => #[491, 3]
  | 1, 2 => #[3, 11]
  | 1, 3 => #[5, 3]
  | 1, 4 => #[3, 5]
  | 1, 5 => #[13]
  | 1, 6 => #[3]
  | 1, 7 => #[5]
  | 1, 8 => #[3]
  | 2, 1 => #[19]
  | 2, 2 => #[3]
  | 2, 3 => #[7]
  | 2, 4 => #[3]
  | _, _ => #[]

private def checkedCell (a : Fin 3) (i : Fin 11) (j : Fin 3) : Bool :=
  let p := supplierTarget a * (2 ^ (i : ℕ) * 23 ^ (j : ℕ)) - 1
  let d := (rowDivisors a i).getD j 0
  if p < supplierCutoff a then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private def checkedRow (a : Fin 3) (i : Fin 11) : Bool :=
  if 0 < (i : ℕ) then (List.finRange 3).all (checkedCell a i) else true

private theorem checked_rows (a : Fin 3) (i : Fin 11) : checkedRow a i = true := by
  fin_cases a <;> fin_cases i <;> rfl

private theorem checked_composite (a : Fin 3) (i : Fin 11) (j : Fin 3)
    (hi : 0 < (i : ℕ)) {p : ℕ}
    (heq : supplierTarget a * (2 ^ (i : ℕ) * 23 ^ (j : ℕ)) = p + 1)
    (hlt : p < supplierCutoff a) : ¬ p.Prime := by
  have ht := checked_rows a i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hcell := ht j (by simp)
  have hcomposite : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors a i).getD j 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, heq, Nat.add_sub_cancel, if_pos hlt] using hcell
  obtain ⟨d, hd1, hdlt, hd⟩ := hcomposite
  exact Nat.not_prime_of_dvd_of_lt hd hd1 hdlt

private theorem prod_factorization_of_subset {k : ℕ} (hk : k ≠ 0)
    {S : Finset ℕ} (hs : k.primeFactors ⊆ S) :
    ∏ r ∈ S, r ^ k.factorization r = k := by
  rw [← Finset.prod_subset hs]
  · exact prod_primeFactors_pow_self hk
  · intro r _ hr
    have h0 : k.factorization r = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa using hr
    rw [h0, pow_zero]

set_option maxHeartbeats 4000000 in
private theorem supplier_bound {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P) (h622 : 6229471 ∈ P)
    {p : ℕ} (hp : p ∈ P) (a : Fin 3) (hd : supplierTarget a ∣ p + 1) :
    supplierCutoff a ≤ p := by
  classical
  by_contra! hlt
  have hOut : p ∉ core622 := by
    intro hpC
    have hnone : ∀ b : Fin 3, ∀ x ∈ core622, ¬ supplierTarget b ∣ x + 1 := by decide
    exact hnone a p hpC hd
  have hlo := third_prime_ge_13677569_of_6229471 hP E hC h168 h622 hp hOut
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hk
  have hknz : k ≠ 0 := Nat.ne_of_gt hkpos
  have hkle : k < 1058 := by
    by_contra! hge
    have hx := Nat.mul_le_mul_left (supplierTarget a) hge
    have hu : supplierCutoff a + 1 ≤ supplierTarget a * 1058 := by fin_cases a <;> decide
    clear * - hk hlt hx hu
    omega
  have hp2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear * - ho
    omega
  have hq2 : ¬ 2 ∣ supplierTarget a := by fin_cases a <;> decide
  have hk2 := (Nat.prime_two.dvd_mul.mp (hk ▸ hp2)).resolve_left hq2
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hrdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hrdiv))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hC' : core622 ⊆ P :=
    Finset.insert_subset_iff.mpr ⟨h622, Finset.insert_subset_iff.mpr ⟨h168, hC⟩⟩
  have hdvd_p {r : ℕ} (h : r ∣ k) : r ∣ p + 1 := by
    rw [hk]
    exact h.mul_left _
  have hclass : ∀ r ∈ core622, r < 529 →
      r = 5 ∨ r ∈ assignedOddFactors := by decide
  have hprovide : ∀ r ∈ assignedOddFactors, ∃ s ∈ knownSuppliers, r ∣ s + 1 := by decide
  have hknown : knownSuppliers ⊆ core622 := by decide
  have hknown_le : ∀ s ∈ knownSuppliers, s ≤ 6229471 := by decide
  have allowed {r : ℕ} (hr : r.Prime) (hdv : r ∣ k) (hr2 : r ≠ 2) (hr23 : r ≠ 23) :
      False := by
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp (hdvd_p hdv)
    have hrlt : r < 529 := by
      obtain ⟨l, hl⟩ := hdv
      have hrn2 : ¬ 2 ∣ r :=
        fun h => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
      have hl2 := (Nat.prime_two.dvd_mul.mp (hl ▸ hk2)).resolve_left hrn2
      have hlpos : 0 < l :=
        Nat.pos_of_ne_zero fun hl0 => hknz (by simpa only [hl0, Nat.mul_zero] using hl)
      have hrl := Nat.mul_le_mul_left r (Nat.le_of_dvd hlpos hl2)
      clear * - hl hrl hkle
      omega
    have hrC : r ∈ core622 := by
      by_contra hrout
      exact (not_lt_of_ge (third_prime_ge_13677569_of_6229471 hP E hC h168 h622 hrP hrout))
        (hrlt.trans (by decide))
    rcases hclass r hrC hrlt with rfl | hassigned
    · exact h5no p hp (hdvd_p hdv)
    · obtain ⟨s, hs, hrs⟩ := hprovide r hassigned
      have hpeq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hC' (hknown hs))
        (hdvd_p hdv) hrs
      exact (not_lt_of_ge (hpeq.symm ▸ hknown_le s hs)) ((by decide : 6229471 < 13677569).trans_le hlo)
  have hs : k.primeFactors ⊆ ({2, 23} : Finset ℕ) := by
    intro q hq
    by_cases hq2 : q = 2
    · simp [hq2]
    by_cases hq23 : q = 23
    · simp [hq23]
    exact (allowed (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1 hq2 hq23).elim
  have hForm : 2 ^ k.factorization 2 * 23 ^ k.factorization 23 = k := by
    simpa [Finset.prod_insert, Finset.prod_singleton, show (2 : ℕ) ≠ 23 by decide]
      using (prod_factorization_of_subset hknz hs)
  have factorization_lt {r j : ℕ} (hr : r.Prime) (hl : 1058 ≤ r ^ j) :
      k.factorization r < j := by
    by_contra! hj
    have hdv : r ^ j ∣ k := (hr.pow_dvd_iff_le_factorization hknz).mpr hj
    exact (not_lt_of_ge (hl.trans (Nat.le_of_dvd hkpos hdv))) hkle
  let i : Fin 11 := ⟨k.factorization 2, factorization_lt Nat.prime_two (by decide)⟩
  let j : Fin 3 := ⟨k.factorization 23, factorization_lt hz (by decide)⟩
  have hi : 0 < (i : ℕ) :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hknz).mp (by simpa using hk2)
  exact checked_composite a i j hi (by simpa only [i, j, hForm] using hk.symm) hlt (hP p hp).1

/-- The three smallest extra primes require simple suppliers beyond the stated cutoffs. -/
theorem suppliers_of_small_primes_after_6229471 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P) (h622 : 6229471 ∈ P)
    {p : ℕ} (hp : p ∈ P) :
    (16777183 ∣ p + 1 → 17750259613 ≤ p) ∧
    (17328127 ∣ p + 1 → 8872001023 ≤ p) ∧
    (25745371 ∣ p + 1 → 823851871 ≤ p) :=
  ⟨supplier_bound hP E hm hC h168 h622 hp 0,
    supplier_bound hP E hm hC h168 h622 hp 1,
    supplier_bound hP E hm hC h168 h622 hp 2⟩

end OMA.Erdos1052Z23With16927And524287
