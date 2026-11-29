import Erdos1052H2Z23SecondPrimeCutoff

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z23Suppliers (has_supplier_of_mod_four_three)

private def availableOddFactors : Finset ℕ := {733, 8191, 8461, 16927, 194671, 524287}

private def assignedOddFactors : Finset ℕ := {3, 7, 13, 103, 367, 823, 4231}

private def knownSuppliers : Finset ℕ := {5, 13, 103, 823, 733, 1685503, 8461}

private def cofactorChoice : Fin 7 → ℕ := ![1, 733, 8191, 8461, 16927, 194671, 524287]

private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 1 => #[5, 19, 5, 5, 223, 5, 95723, 3, 3, 3, 3, 3, 0, 0, 7, 367, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 5]
  | 2 => #[3, 3, 3, 3, 3, 3, 0, 5, 21997, 5, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 41263, 0, 0, 0, 0, 0, 0, 3]
  | 3 => #[7, 13, 7, 37, 7, 0, 0, 3, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3]
  | 4 => #[3, 3, 3, 3, 3, 0, 0, 79, 11, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 5]
  | 5 => #[5, 17, 5, 5, 11, 0, 0, 3, 3, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 3]
  | 6 => #[3, 3, 3, 3, 3, 0, 0, 5, 433, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 7]
  | 7 => #[101, 83, 97, 119233, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 5]
  | 8 => #[3, 3, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 3]
  | 9 => #[5, 182047, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 19]
  | 10 => #[3, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3]
  | 11 => #[11, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 5]
  | 12 => #[3, 0, 0, 0, 0, 0, 0, 269]
  | 13 => #[5, 0, 0, 0, 0, 0, 0, 3]
  | 14 => #[3, 0, 0, 0, 0, 0, 0, 5]
  | 15 => #[7, 0, 0, 0, 0, 0, 0, 3]
  | 16 => #[3]
  | 17 => #[5]
  | 18 => #[3]
  | 19 => #[31]
  | 20 => #[3]
  | _ => #[]

private def cofactor (i : Fin 21) (j : Fin 5) (r : Fin 7) : ℕ :=
  2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactorChoice r

private def divisorWitness (i : Fin 21) (j : Fin 5) (r : Fin 7) : ℕ :=
  (rowDivisors i).getD ((j : ℕ) * 7 + (r : ℕ)) 0

private def checkedCell (i : Fin 21) (j : Fin 5) (r : Fin 7) : Bool :=
  let k := cofactor i j r
  let d := divisorWitness i j r
  let q := 1685503 * k - 1
  if k < 1501184 then decide (1 < d ∧ d < q ∧ d ∣ q) else true

private def checkedRow (i : Fin 21) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 5).all (fun j => (List.finRange 7).all (fun r => checkedCell i j r))
  else true

set_option maxRecDepth 16384 in
private theorem checked_rows (i : Fin 21) : checkedRow i = true := by
  fin_cases i <;> rfl

private theorem checked_composite (i : Fin 21) (j : Fin 5) (r : Fin 7)
    (hi : 0 < (i : ℕ)) (hk : cofactor i j r < 1501184) :
    ∃ d, 1 < d ∧ d < 1685503 * cofactor i j r - 1 ∧
      d ∣ 1685503 * cofactor i j r - 1 := by
  have ht := checked_rows i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hcell := ht j (by simp) r (by simp)
  refine ⟨divisorWitness i j r, of_decide_eq_true ?_⟩
  simpa only [checkedCell, if_pos hk] using hcell

private theorem find_cofactor_choice {r : ℕ} (hr : r ∈ insert 1 availableOddFactors) :
    ∃ i : Fin 7, cofactorChoice i = r := by
  simp only [availableOddFactors, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩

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
/-- In this branch, a simple prime supplying 1685503 is at least 2530250135551. -/
theorem supplier_1685503_ge_2530250135551 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hd : 1685503 ∣ p + 1) : 2530250135551 ≤ p := by
  classical
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hk
  have hknz : k ≠ 0 := Nat.ne_of_gt hkpos
  have hkle : k < 1501184 := by
    by_contra! hge
    have hx := Nat.mul_le_mul_left 1685503 hge
    clear * - hk hlt hx
    omega
  have hp2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear * - ho
    omega
  have hk2 := (Nat.prime_two.dvd_mul.mp (hk ▸ hp2)).resolve_left (by decide)
  have hkge : 2 ≤ k := Nat.le_of_dvd hkpos hk2
  have hpbig : 1685503 < p := by
    have hmul := Nat.mul_le_mul_left 1685503 hkge
    clear * - hk hmul
    omega
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hrdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hrdiv))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hC' : insert 1685503 extendedCore ⊆ P := Finset.insert_subset_iff.mpr ⟨h168, hC⟩
  have hdvd_p {r : ℕ} (h : r ∣ k) : r ∣ p + 1 := by
    rw [hk]
    exact h.mul_left _
  have hlower := second_prime_ge_4280117_of_1685503 hP E hC h168
  have hclass : ∀ r ∈ insert 1685503 extendedCore, r < 750592 →
      r ∈ availableOddFactors ∨ r = 5 ∨ r ∈ assignedOddFactors := by decide
  have hprovide : ∀ r ∈ assignedOddFactors, ∃ s ∈ knownSuppliers, r ∣ s + 1 := by decide
  have hknown : knownSuppliers ⊆ insert 1685503 extendedCore := by decide
  have hknown_le : ∀ s ∈ knownSuppliers, s ≤ 1685503 := by decide
  have allowed {r : ℕ} (hr : r.Prime) (hdv : r ∣ k) (hr2 : r ≠ 2) (hr23 : r ≠ 23) :
      r ∈ availableOddFactors := by
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp (hdvd_p hdv)
    have hrlt : r < 750592 := by
      obtain ⟨l, hl⟩ := hdv
      have hrn2 : ¬ 2 ∣ r :=
        fun h => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
      have hl2 := (Nat.prime_two.dvd_mul.mp (hl ▸ hk2)).resolve_left hrn2
      have hlpos : 0 < l :=
        Nat.pos_of_ne_zero fun hl0 => hknz (by simpa only [hl0, Nat.mul_zero] using hl)
      have hrl := Nat.mul_le_mul_left r (Nat.le_of_dvd hlpos hl2)
      clear * - hl hrl hkle
      omega
    have hrC : r ∈ insert 1685503 extendedCore := by
      by_contra hrout
      exact (not_lt_of_ge (hlower r hrP hrout)) (hrlt.trans (by decide))
    rcases hclass r hrC hrlt with hall | rfl | hassigned
    · exact hall
    · exact (h5no p hp (hdvd_p hdv)).elim
    · obtain ⟨s, hs, hrs⟩ := hprovide r hassigned
      have hpeq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hC' (hknown hs))
        (hdvd_p hdv) hrs
      exact (not_lt_of_ge (hpeq.symm ▸ hknown_le s hs)) hpbig |>.elim
  have hbig : ∀ r ∈ availableOddFactors, ∀ s ∈ availableOddFactors, r ≠ s →
      1501184 ≤ r * s := by decide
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
  have factorization_lt {r j : ℕ} (hr : r.Prime) (hpow : 1501184 ≤ r ^ j) :
      k.factorization r < j := by
    by_contra! hj
    have hdv : r ^ j ∣ k := (hr.pow_dvd_iff_le_factorization hknz).mpr hj
    exact (not_lt_of_ge (hpow.trans (Nat.le_of_dvd hkpos hdv))) hkle
  obtain ⟨r, hr, hform⟩ := hform
  obtain ⟨a, har⟩ := find_cofactor_choice hr
  let i : Fin 21 := ⟨k.factorization 2, factorization_lt Nat.prime_two (by decide)⟩
  let j : Fin 5 := ⟨k.factorization 23, factorization_lt hz (by decide)⟩
  have hi : 0 < (i : ℕ) := (Nat.prime_two.pow_dvd_iff_le_factorization hknz).mp (by simpa using hk2)
  have hcof : cofactor i j a = k := by
    simpa only [i, j, cofactor, har] using hform.symm
  obtain ⟨d, hd1, hdlt, hdiv⟩ := checked_composite i j a hi (hcof.symm ▸ hkle)
  rw [hcof, ← hk, Nat.add_sub_cancel] at hdlt hdiv
  exact (Nat.not_prime_of_dvd_of_lt hdiv hd1 hdlt) (hP p hp).1

/-- If 1685503 divides in the simple-prime part, its simple supplier is unique and far. -/
theorem unique_supplier_of_1685503_far {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P) :
    ∃! p, p ∈ P ∧ 1685503 ∣ p + 1 ∧ 2530250135551 ≤ p := by
  have hm' : 2 ∣ m := by omega
  obtain ⟨p, hp, hd⟩ := has_supplier_of_mod_four_three hP E hm' he h168 (by decide)
  have hlo := supplier_1685503_ge_2530250135551 hP E hm hC h168 hp hd
  refine ⟨p, ⟨hp, hd, hlo⟩, ?_⟩
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hrdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  intro q hq
  exact F3 1685503 (hP _ h168).1 (by decide) (by decide) q hq.1 p hp hq.2.1 hd

end OMA.Erdos1052Z23With16927And524287
