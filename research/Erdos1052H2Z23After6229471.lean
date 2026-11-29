import Erdos1052H2Z23After1685503

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z23Suppliers (has_supplier_of_mod_four_three)

private def core622 : Finset ℕ := insert 6229471 (insert 1685503 extendedCore)
private def availableOddFactors : Finset ℕ := {733, 8191, 8461, 16927}
private def assignedOddFactors : Finset ℕ := {3, 7, 13, 103, 367, 823, 4231, 194671}
private def knownSuppliers : Finset ℕ := {5, 13, 103, 823, 733, 1685503, 8461, 6229471}

private def cofactorChoice : Fin 5 → ℕ := ![1, 733, 8191, 8461, 16927]
private def supplierTarget : Fin 6 → ℕ := ![733, 8191, 8461, 16927, 524287, 6229471]
private def supplierCutoff : Fin 6 → ℕ :=
  ![69054463, 138657247, 286438693, 277298113, 406591908517, 102051193921]

private def nearSuppliers : Fin 6 → Finset ℕ :=
  ![∅, ∅, {17328127}, {71635063}, {16777183}, {49835767, 797372287}]

-- Each entry supplies a proper divisor when the candidate is in the interval being checked.
private def rowDivisors (target exponent : ℕ) : Array ℕ :=
  match target, exponent with
  | 0, 1 => #[0, 0, 0, 0, 29, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 0, 2 => #[0, 0, 3, 3, 3, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 191]
  | 0, 3 => #[0, 0, 13, 3733]
  | 0, 5 => #[0, 191]
  | 0, 6 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 0, 7 => #[0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 0, 10 => #[0, 0, 0, 0, 0, 5]
  | 0, 11 => #[0, 0, 0, 0, 0, 3]
  | 0, 15 => #[13]
  | 0, 16 => #[3]
  | 1, 1 => #[0, 0, 17, 263]
  | 1, 2 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 1, 3 => #[0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 11]
  | 1, 4 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 1, 7 => #[0, 0, 0, 0, 0, 3]
  | 1, 8 => #[0, 0, 0, 0, 0, 7]
  | 1, 9 => #[0, 0, 0, 0, 0, 3]
  | 1, 11 => #[1531]
  | 1, 12 => #[3]
  | 1, 13 => #[11]
  | 1, 14 => #[3]
  | 2, 1 => #[0, 0, 263, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 2, 2 => #[0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 3]
  | 2, 3 => #[0, 3733, 0, 0, 0, 0, 0, 0, 0, 0, 2447]
  | 2, 4 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 2, 5 => #[0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 739]
  | 2, 7 => #[0, 0, 0, 0, 0, 3]
  | 2, 8 => #[0, 0, 0, 0, 0, 4933]
  | 2, 9 => #[0, 0, 0, 0, 0, 3]
  | 2, 10 => #[0, 0, 0, 0, 0, 29]
  | 2, 12 => #[3]
  | 2, 13 => #[103]
  | 2, 14 => #[3]
  | 2, 15 => #[1237]
  | 3, 1 => #[0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 3, 2 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 3, 3 => #[0, 13]
  | 3, 4 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 3, 6 => #[0, 0, 0, 0, 0, 17]
  | 3, 7 => #[0, 0, 0, 0, 0, 3]
  | 3, 8 => #[0, 0, 0, 0, 0, 5]
  | 3, 9 => #[0, 0, 0, 0, 0, 3]
  | 3, 10 => #[3]
  | 3, 11 => #[5]
  | 3, 12 => #[3]
  | 3, 13 => #[139]
  | 4, 1 => #[0, 59, 1447, 347, 613, 3, 3, 3, 3, 0, 5, 0, 0, 0, 0, 3, 0, 0, 0, 0, 331]
  | 4, 2 => #[0, 3, 3, 3, 3, 7, 24223, 7, 0, 0, 3, 0, 0, 0, 0, 5]
  | 4, 3 => #[0, 1951, 5, 5, 7, 3, 3, 0, 0, 0, 127, 0, 0, 0, 0, 3]
  | 4, 4 => #[0, 3, 3, 3, 3, 5, 17, 0, 0, 0, 3, 0, 0, 0, 0, 17]
  | 4, 5 => #[0, 13, 7817, 11, 3491, 3, 3, 0, 0, 0, 5, 0, 0, 0, 0, 3]
  | 4, 6 => #[3, 3, 3, 3, 0, 11, 0, 0, 0, 0, 3]
  | 4, 7 => #[5, 58549, 0, 0, 0, 3, 0, 0, 0, 0, 7]
  | 4, 8 => #[3, 3, 0, 0, 0, 5, 0, 0, 0, 0, 3]
  | 4, 9 => #[7, 11, 0, 0, 0, 3, 0, 0, 0, 0, 5]
  | 4, 10 => #[3, 3, 0, 0, 0, 353, 0, 0, 0, 0, 3]
  | 4, 11 => #[5, 0, 0, 0, 0, 3]
  | 4, 12 => #[3, 0, 0, 0, 0, 5]
  | 4, 13 => #[59, 0, 0, 0, 0, 3]
  | 4, 14 => #[3, 0, 0, 0, 0, 7]
  | 4, 15 => #[5, 0, 0, 0, 0, 3]
  | 4, 16 => #[3]
  | 4, 17 => #[20897]
  | 4, 18 => #[3]
  | 4, 19 => #[5]
  | 5, 1 => #[0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 11]
  | 5, 2 => #[3, 3, 0, 0, 0, 13, 0, 0, 0, 0, 3]
  | 5, 3 => #[0, 7, 0, 0, 0, 3, 0, 0, 0, 0, 277]
  | 5, 4 => #[3, 3, 0, 0, 0, 521, 0, 0, 0, 0, 3]
  | 5, 5 => #[17, 0, 0, 0, 0, 3]
  | 5, 6 => #[3, 0, 0, 0, 0, 19]
  | 5, 7 => #[0, 0, 0, 0, 0, 3]
  | 5, 8 => #[3, 0, 0, 0, 0, 19087]
  | 5, 9 => #[227, 0, 0, 0, 0, 3]
  | 5, 10 => #[3]
  | 5, 11 => #[11]
  | 5, 12 => #[3]
  | 5, 13 => #[17]
  | _, _ => #[]

private def cofactor (i : Fin 20) (j : Fin 5) (r : Fin 5) : ℕ :=
  2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactorChoice r

private def divisorWitness (a : Fin 6) (i : Fin 20) (j : Fin 5) (r : Fin 5) : ℕ :=
  (rowDivisors a i).getD ((j : ℕ) * 5 + (r : ℕ)) 0

private def checkedCell (a : Fin 6) (i : Fin 20) (j : Fin 5) (r : Fin 5) : Bool :=
  let p := supplierTarget a * cofactor i j r - 1
  let d := divisorWitness a i j r
  if 13677569 ≤ p ∧ p < supplierCutoff a ∧ p ∉ nearSuppliers a then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (a : Fin 6) (i : Fin 20) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 5).all (fun j => (List.finRange 5).all (fun r => checkedCell a i j r))
  else true

set_option maxRecDepth 16384 in
private theorem checked_rows (a : Fin 6) (i : Fin 20) : checkedRow a i = true := by
  fin_cases a <;> fin_cases i <;> rfl

private theorem checked_composite (a : Fin 6) (i : Fin 20) (j : Fin 5) (r : Fin 5)
    (hi : 0 < (i : ℕ)) {p : ℕ} (heq : supplierTarget a * cofactor i j r = p + 1)
    (hlo : 13677569 ≤ p) (hhi : p < supplierCutoff a) (hn : p ∉ nearSuppliers a) :
    ¬ p.Prime := by
  have ht := checked_rows a i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hcell := ht j (by simp) r (by simp)
  have hcheck : 13677569 ≤ p ∧ p < supplierCutoff a ∧ p ∉ nearSuppliers a := ⟨hlo, hhi, hn⟩
  have hcomposite : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨divisorWitness a i j r, of_decide_eq_true ?_⟩
    simpa only [checkedCell, heq, Nat.add_sub_cancel, if_pos hcheck] using hcell
  obtain ⟨d, hd1, hdlt, hd⟩ := hcomposite
  exact Nat.not_prime_of_dvd_of_lt hd hd1 hdlt

private theorem find_cofactor_choice {r : ℕ} (hr : r ∈ insert 1 availableOddFactors) :
    ∃ i : Fin 5, cofactorChoice i = r := by
  simp only [availableOddFactors, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩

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
    {p : ℕ} (hp : p ∈ P) (a : Fin 6) (hd : supplierTarget a ∣ p + 1) :
    p ∈ nearSuppliers a ∨ supplierCutoff a ≤ p := by
  classical
  by_contra! h
  obtain ⟨hn, hlt⟩ := h
  have hOut : p ∉ core622 := by
    intro hpC
    have hnone : ∀ b : Fin 6, ∀ x ∈ core622, ¬ supplierTarget b ∣ x + 1 := by decide
    exact hnone a p hpC hd
  have hlo := third_prime_ge_13677569_of_6229471 hP E hC h168 h622 hp hOut
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hk
  have hknz : k ≠ 0 := Nat.ne_of_gt hkpos
  have hkle : k < 775514 := by
    by_contra! hge
    have hx := Nat.mul_le_mul_left (supplierTarget a) hge
    have hu : supplierCutoff a + 1 ≤ supplierTarget a * 775514 := by fin_cases a <;> decide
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
  have hclass : ∀ r ∈ core622, r < 387757 →
      r ∈ availableOddFactors ∨ r = 5 ∨ r ∈ assignedOddFactors := by decide
  have hprovide : ∀ r ∈ assignedOddFactors, ∃ s ∈ knownSuppliers, r ∣ s + 1 := by decide
  have hknown : knownSuppliers ⊆ core622 := by decide
  have hknown_le : ∀ s ∈ knownSuppliers, s ≤ 6229471 := by decide
  have allowed {r : ℕ} (hr : r.Prime) (hdv : r ∣ k) (hr2 : r ≠ 2) (hr23 : r ≠ 23) :
      r ∈ availableOddFactors := by
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp (hdvd_p hdv)
    have hrlt : r < 387757 := by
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
    rcases hclass r hrC hrlt with hall | rfl | hassigned
    · exact hall
    · exact (h5no p hp (hdvd_p hdv)).elim
    · obtain ⟨s, hs, hrs⟩ := hprovide r hassigned
      have hpeq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hC' (hknown hs))
        (hdvd_p hdv) hrs
      exact (not_lt_of_ge (hpeq.symm ▸ hknown_le s hs)) (show 6229471 < p from (by decide : 6229471 < 13677569).trans_le hlo) |>.elim
  have hbig : ∀ r ∈ availableOddFactors, ∀ s ∈ availableOddFactors, r ≠ s →
      775514 ≤ r * s := by decide
  have hform : ∃ r ∈ insert 1 availableOddFactors,
      k = 2 ^ k.factorization 2 * 23 ^ k.factorization 23 * r := by
    by_cases hx : ∃ r ∈ k.primeFactors, r ≠ 2 ∧ r ≠ 23
    · obtain ⟨r, hr, hr2, hr23⟩ := hx
      have hr' := Nat.mem_primeFactors.mp hr
      have hR := allowed hr'.1 hr'.2.1 hr2 hr23
      have hs : k.primeFactors ⊆ ({2, 23, r} : Finset ℕ) := by
        intro q hq
        by_cases hq2 : q = 2
        · simp [hq2]
        by_cases hq23 : q = 23
        · simp [hq23]
        have hq' := Nat.mem_primeFactors.mp hq
        have hQ := allowed hq'.1 hq'.2.1 hq2 hq23
        have hqr : q = r := by
          by_contra hne
          have hcop := (Nat.coprime_primes hq'.1 hr'.1).mpr hne
          have hmul := Nat.le_of_dvd hkpos
            (hcop.mul_dvd_of_dvd_of_dvd hq'.2.1 hr'.2.1)
          exact (not_lt_of_ge ((hbig q hQ r hR hne).trans hmul)) hkle
        simp [hqr]
      have hrge : 1 ≤ k.factorization r :=
        (hr'.1.pow_dvd_iff_le_factorization hknz).mp (by simpa using hr'.2.1)
      have hrlt : k.factorization r < 2 := by
        by_contra! h
        have hdiv : r ^ 2 ∣ k := (hr'.1.pow_dvd_iff_le_factorization hknz).mpr h
        exact F6 r hr'.1 hr2 (Finset.notMem_singleton.mpr hr23) p hp
          (by simpa [pow_two] using hdvd_p hdiv)
      have hpow : k.factorization r = 1 := by omega
      refine ⟨r, Finset.mem_insert.mpr (Or.inr hR), ?_⟩
      have hprod := prod_factorization_of_subset hknz hs
      simpa [Finset.prod_insert, Finset.prod_singleton, hr2.symm, hr23.symm, hpow,
        Nat.mul_assoc, show (2 : ℕ) ≠ 23 by decide] using hprod.symm
    · have hs : k.primeFactors ⊆ ({2, 23} : Finset ℕ) := by
        intro q hq
        by_cases hq2 : q = 2
        · simp [hq2]
        by_cases hq23 : q = 23
        · simp [hq23]
        exact (hx ⟨q, hq, hq2, hq23⟩).elim
      refine ⟨1, Finset.mem_insert_self _ _, ?_⟩
      simpa [Finset.prod_insert, Finset.prod_singleton, show (2 : ℕ) ≠ 23 by decide]
        using (prod_factorization_of_subset hknz hs).symm
  have factorization_lt {r j : ℕ} (hr : r.Prime) (hpow : 775514 ≤ r ^ j) :
      k.factorization r < j := by
    by_contra! hj
    have hdv : r ^ j ∣ k := (hr.pow_dvd_iff_le_factorization hknz).mpr hj
    exact (not_lt_of_ge (hpow.trans (Nat.le_of_dvd hkpos hdv))) hkle
  obtain ⟨r, hr, hform⟩ := hform
  obtain ⟨b, har⟩ := find_cofactor_choice hr
  let i : Fin 20 := ⟨k.factorization 2, factorization_lt Nat.prime_two (by decide)⟩
  let j : Fin 5 := ⟨k.factorization 23, factorization_lt hz (by decide)⟩
  have hi : 0 < (i : ℕ) := (Nat.prime_two.pow_dvd_iff_le_factorization hknz).mp (by simpa using hk2)
  have hcof : cofactor i j b = k := by
    simpa only [i, j, cofactor, har] using hform.symm
  exact checked_composite a i j b hi (by simpa only [hcof] using hk.symm) hlo hlt hn (hP p hp).1

/-- The case with 6229471 narrows the possible simple suppliers of the six unassigned primes. -/
theorem simple_supplier_bounds_after_6229471 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P) (h622 : 6229471 ∈ P)
    {p : ℕ} (hp : p ∈ P) :
    (733 ∣ p + 1 → 69054463 ≤ p) ∧
    (8191 ∣ p + 1 → 138657247 ≤ p) ∧
    (8461 ∣ p + 1 → p = 17328127 ∨ 286438693 ≤ p) ∧
    (16927 ∣ p + 1 → p = 71635063 ∨ 277298113 ≤ p) ∧
    (524287 ∣ p + 1 → p = 16777183 ∨ 406591908517 ≤ p) ∧
    (6229471 ∣ p + 1 → p = 49835767 ∨ p = 797372287 ∨ 102051193921 ≤ p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd
    simpa [nearSuppliers, supplierCutoff, or_assoc] using supplier_bound hP E hm hC h168 h622 hp 0 hd
  · intro hd
    simpa [nearSuppliers, supplierCutoff, or_assoc] using supplier_bound hP E hm hC h168 h622 hp 1 hd
  · intro hd
    simpa [nearSuppliers, supplierCutoff, or_assoc] using supplier_bound hP E hm hC h168 h622 hp 2 hd
  · intro hd
    simpa [nearSuppliers, supplierCutoff, or_assoc] using supplier_bound hP E hm hC h168 h622 hp 3 hd
  · intro hd
    simpa [nearSuppliers, supplierCutoff, or_assoc] using supplier_bound hP E hm hC h168 h622 hp 4 hd
  · intro hd
    simpa [nearSuppliers, supplierCutoff, or_assoc] using supplier_bound hP E hm hC h168 h622 hp 5 hd

/-- The simple supplier of 6229471 is unique and has only two candidates below 102051193921. -/
theorem unique_supplier_of_6229471 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P)
    (h622 : 6229471 ∈ P) :
    ∃! p, p ∈ P ∧ 6229471 ∣ p + 1 ∧
      (p = 49835767 ∨ p = 797372287 ∨ 102051193921 ≤ p) := by
  have hmEven : 2 ∣ m := by omega
  obtain ⟨p, hp, hd⟩ := has_supplier_of_mod_four_three hP E hmEven he h622 (by decide)
  have hcases := (simple_supplier_bounds_after_6229471 hP E hm hC h168 h622 hp).2.2.2.2.2 hd
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hrdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  refine ⟨p, ⟨hp, hd, hcases⟩, ?_⟩
  intro q hq
  exact F3 6229471 (hP _ h622).1 (by decide) (by decide) q hq.1 p hp hq.2.1 hd

end OMA.Erdos1052Z23With16927And524287
