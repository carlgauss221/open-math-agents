import Erdos1052Z11AllSmallThreePresent
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AllSmallThreePresentExtended

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_mul_le prod_primeFactors_pow_self)
open OMA.Erdos1052Z11AllSmallThreePresent (core additional_below_676147_of_balance)
open OMA.Erdos1052Z11Source5503At862117 (source5503_cases_of_balance)
open OMA.Erdos1052Z11UniqueSource16381 (source_ge720763)
open private factorization_le_of_lt_power from Erdos1052Z11FirstAfter234211
open private core_successor_support from Erdos1052Z11AllSmallThreePresent
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

private def cofactors : List ℕ := [1, 127, 16381, 58321, 234211]

private def cofactor (i j k l : ℕ) : ℕ :=
  127 ^ i * 16381 ^ j * 58321 ^ k * 234211 ^ l

private theorem checkedCofactors :
    (List.range 2).all (fun i => (List.range 2).all (fun j => (List.range 2).all (fun k =>
      (List.range 2).all (fun l =>
        decide (1724233 < cofactor i j k l ∨ cofactor i j k l ∈ cofactors))))) = true := by
  decide +kernel

private theorem cofactor_mem {i j k l : ℕ}
    (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) (hl : l ≤ 1)
    (hbound : cofactor i j k l ≤ 1724233) : cofactor i j k l ∈ cofactors := by
  have h₁ := List.all_eq_true.mp checkedCofactors i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h₃ := List.all_eq_true.mp h₂ k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h₄ := List.all_eq_true.mp h₃ l (List.mem_range.mpr (Nat.lt_succ_of_le hl))
  exact (of_decide_eq_true h₄).resolve_left (not_lt_of_ge hbound)

private theorem shape_of_supported_successor {p : ℕ}
    (bound : p < 1724233)
    (support : (p + 1).primeFactors ⊆ ({2, 11, 127, 16381, 58321, 234211} : Finset ℕ))
    (squarefree : ∀ q ∈ ({127, 16381, 58321, 234211} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 20, ∃ b ≤ 5, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hx : x ≠ 0 := Nat.succ_ne_zero p
  have xbound : x ≤ 1724233 := Nat.succ_le_of_lt bound
  let S : Finset ℕ := {2, 11, 127, 16381, 58321, 234211}
  have hprod : ∏ q ∈ S, q ^ x.factorization q = x := by
    calc
      _ = ∏ q ∈ x.primeFactors, q ^ x.factorization q := by
        symm
        apply Finset.prod_subset support
        intro q _ hq
        have hz : x.factorization q = 0 := by
          by_contra hh
          exact hq (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hh)
        simp [hz]
      _ = x := prod_primeFactors_pow_self hx
  have small (q : ℕ) (hq : q.Prime) (hqS : q ∈ ({127, 16381, 58321, 234211} : Finset ℕ)) :
      x.factorization q ≤ 1 := by
    by_contra! h
    have hd := (hq.pow_dvd_iff_le_factorization hx).mpr h
    exact squarefree q hqS (by simpa only [pow_two] using hd)
  let c := cofactor (x.factorization 127) (x.factorization 16381)
    (x.factorization 58321) (x.factorization 234211)
  have expanded : ∏ q ∈ S, q ^ x.factorization q =
      2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c := by
    dsimp only [S, c, cofactor]
    rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({11, 127, 16381, 58321, 234211} : Finset ℕ)),
        Finset.prod_insert (by decide : (11 : ℕ) ∉ ({127, 16381, 58321, 234211} : Finset ℕ)),
        Finset.prod_insert (by decide : (127 : ℕ) ∉ ({16381, 58321, 234211} : Finset ℕ)),
        Finset.prod_insert (by decide : (16381 : ℕ) ∉ ({58321, 234211} : Finset ℕ)),
        Finset.prod_insert (by decide : (58321 : ℕ) ∉ ({234211} : Finset ℕ)),
        Finset.prod_singleton]
    simp only [mul_assoc]
  have form : 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c = x :=
    expanded.symm.trans hprod
  have cb : c ≤ 1724233 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := form
    _ ≤ 1724233 := xbound
  have ha : x.factorization 2 ≤ 20 :=
    factorization_le_of_lt_power hx Nat.prime_two (lt_of_le_of_lt xbound (by decide))
  have hb : x.factorization 11 ≤ 5 :=
    factorization_le_of_lt_power hx (by decide) (lt_of_le_of_lt xbound (by decide))
  exact ⟨x.factorization 2, ha, x.factorization 11, hb, c,
    cofactor_mem (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide)) cb, form⟩

private def compositeCases : List (ℕ × ℕ) := [
  (681471, 3),
  (715263, 3),
  (720895, 5),
  (933135, 3),
  (936843, 3),
  (937023, 3),
  (983487, 3),
  (991231, 23),
  (1040383, 17),
  (1048383, 3),
  (1048575, 3),
  (1283061, 3),
  (1288407, 3),
  (1352295, 3),
  (1362943, 83),
  (1430527, 7),
  (1441527, 3),
  (1441791, 3)
]


private def compositeWitness (p : ℕ) : ℕ :=
  (((compositeCases.find? (fun row => row.1 == p)).map Prod.snd).getD 0)

private def verifiedRow (p c : ℕ) : Bool :=
  if 676147 ≤ p ∧ p < 1724233 ∧ (c ≠ 16381 ∨ 720763 ≤ p) ∧ p ≠ 676147 ∧ p ≠ 720763 then
    let d := compositeWitness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedA (a : ℕ) : Bool :=
  (List.range 6).all (fun b =>
    cofactors.all (fun c => verifiedRow (2 ^ a * 11 ^ b * c - 1) c))

private theorem checked_a_0 : checkedA 0 = true := by decide
private theorem checked_a_1 : checkedA 1 = true := by decide
private theorem checked_a_2 : checkedA 2 = true := by decide
private theorem checked_a_3 : checkedA 3 = true := by decide
private theorem checked_a_4 : checkedA 4 = true := by decide
private theorem checked_a_5 : checkedA 5 = true := by decide
private theorem checked_a_6 : checkedA 6 = true := by decide
private theorem checked_a_7 : checkedA 7 = true := by decide
private theorem checked_a_8 : checkedA 8 = true := by decide
private theorem checked_a_9 : checkedA 9 = true := by decide
private theorem checked_a_10 : checkedA 10 = true := by decide
private theorem checked_a_11 : checkedA 11 = true := by decide
private theorem checked_a_12 : checkedA 12 = true := by decide
private theorem checked_a_13 : checkedA 13 = true := by decide
private theorem checked_a_14 : checkedA 14 = true := by decide
private theorem checked_a_15 : checkedA 15 = true := by decide
private theorem checked_a_16 : checkedA 16 = true := by decide
private theorem checked_a_17 : checkedA 17 = true := by decide
private theorem checked_a_18 : checkedA 18 = true := by decide
private theorem checked_a_19 : checkedA 19 = true := by decide
private theorem checked_a_20 : checkedA 20 = true := by decide

private theorem checked_rows (a : ℕ) (ha : a ≤ 20) : checkedA a = true := by
  interval_cases a
  · exact checked_a_0
  · exact checked_a_1
  · exact checked_a_2
  · exact checked_a_3
  · exact checked_a_4
  · exact checked_a_5
  · exact checked_a_6
  · exact checked_a_7
  · exact checked_a_8
  · exact checked_a_9
  · exact checked_a_10
  · exact checked_a_11
  · exact checked_a_12
  · exact checked_a_13
  · exact checked_a_14
  · exact checked_a_15
  · exact checked_a_16
  · exact checked_a_17
  · exact checked_a_18
  · exact checked_a_19
  · exact checked_a_20

private theorem candidate_of_shape {p a b c : ℕ}
    (hp : p.Prime) (hlo : 676147 ≤ p) (hhi : p < 1724233)
    (ha : a ≤ 20) (hb : b ≤ 5) (hc : c ∈ cofactors)
    (hallowed : c ≠ 16381 ∨ 720763 ≤ p)
    (h : 2 ^ a * 11 ^ b * c = p + 1) :
    p = 676147 ∨ p = 720763 := by
  by_contra! hne
  have h_a := checked_rows a ha
  unfold checkedA at h_a
  have h_b := List.all_eq_true.mp h_a b (List.mem_range.mpr (Nat.lt_succ_of_le hb))
  have row := List.all_eq_true.mp h_b c hc
  have hsub : 2 ^ a * 11 ^ b * c - 1 = p := by rw [h, Nat.add_sub_cancel]
  rw [hsub] at row
  have hcond : 676147 ≤ p ∧ p < 1724233 ∧ (c ≠ 16381 ∨ 720763 ≤ p) ∧
      p ≠ 676147 ∧ p ≠ 720763 :=
    ⟨hlo, hhi, hallowed, hne.1, hne.2⟩
  have witness : 1 < compositeWitness p ∧ compositeWitness p < p ∧ compositeWitness p ∣ p :=
    of_decide_eq_true (by simpa only [verifiedRow, if_pos hcond] using row)
  exact Nat.not_prime_of_dvd_of_lt witness.2.2 witness.1 witness.2.1 hp

def candidates : Finset ℕ :=
  {466567, 468421, 524287, 676147, 720763, 1048573, 1352293, 1397761}

/-- Above 676147 the two new sources of earlier additional primes and the
small source of 5503 can be included in the same classification. -/
theorem additional_below_1724233_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core) (hhi : p < 1724233) :
    p ∈ candidates := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, F6, _, _⟩ := facts hP hK E
  revert hp hout hhi
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hout hhi
    by_cases hsmall : p < 676147
    · rcases additional_below_676147_of_balance hP E hm he hC hp hout hsmall with rfl | rfl | rfl <;>
        decide
    have hlo : 676147 ≤ p := Nat.le_of_not_gt hsmall
    by_cases h5503d : 5503 ∣ p + 1
    · rcases source5503_cases_of_balance hP hm he (hC (by decide)) (hC (by decide))
          (hC (by decide)) E hp h5503d with rfl | hfar
      · decide
      · omega
    by_cases hExt : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 11 ∧ q ∣ p + 1 ∧ q ∉ core
    · obtain ⟨q, hqP, hq2, hq11, hqd, hqout⟩ := hExt
      have hqP' := F1 q hqP hq2 (Finset.notMem_singleton.mpr hq11) p hp hqd
      have sm := two_mul_le hqP hq2 (hP p hp).1 (hP p hp).2 hqd
      have hq2le := hqP.two_le
      have hqLt : q < p := by omega
      have hqcases := ih q hqLt hqP' hqout (hqLt.trans hhi)
      simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hqcases
      have hqlow : 466567 ≤ q := by omega
      have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr
        (hqP.odd_of_ne_two hq2).not_two_dvd_nat
      obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd
        (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hqd
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
      have hk1 : k = 1 := by
        by_contra hk'
        have hk2 : 2 ≤ k := by omega
        have hlarge : (2 * 466567) * 2 ≤ (2 * q) * k :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hqlow) hk2
        rw [← hk] at hlarge
        omega
      rw [hk1, mul_one] at hk
      rcases hqcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have heq : p = 933133 := by omega
        subst p
        exact ((by norm_num : ¬ Nat.Prime 933133) (hP _ hp).1).elim
      · have heq : p = 936841 := by omega
        subst p
        exact ((by norm_num : ¬ Nat.Prime 936841) (hP _ hp).1).elim
      · have heq : p = 1048573 := by omega
        subst p
        decide
      · have heq : p = 1352293 := by omega
        subst p
        decide
      · have heq : p = 1441525 := by omega
        subst p
        exact ((by norm_num : ¬ Nat.Prime 1441525) (hP _ hp).1).elim
      · omega
      · omega
      · omega
    have hs : (p + 1).primeFactors ⊆ ({2, 11, 127, 16381, 58321, 234211} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      by_cases hq2 : q = 2
      · subst q; decide
      by_cases hq11 : q = 11
      · subst q; decide
      have hqC : q ∈ core := by
        by_contra hqout
        exact hExt ⟨q, hqP, hq2, hq11, hqd, hqout⟩
      have hq' := core_successor_support hP E hm he hC hp hout hhi h5503d hqP hqC hqd
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq')
    obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor hhi hs (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        exact F6 _ (hP _ (hC (by decide))).1 (by decide) (by decide) p hp)
    have hallowed : c ≠ 16381 ∨ 720763 ≤ p := by
      by_cases hc' : c = 16381
      · right
        have hdivide : 16381 ∣ p + 1 := by
          rw [← hshape, hc']
          exact dvd_mul_left _ _
        exact source_ge720763 hP hm he E (hC (by decide)) hp hdivide
      · exact Or.inl hc'
    rcases candidate_of_shape (hP p hp).1 hlo hhi ha hb hc hallowed hshape with rfl | rfl <;>
      decide

/-- The two additional sources beyond 720763 require their corresponding
smaller simple prime. -/
theorem smaller_primes_of_sources_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    (1048573 ∈ P → 524287 ∈ P) ∧ (1352293 ∈ P → 676147 ∈ P) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
  have F1 := (facts hP hK E).1
  exact ⟨fun h => F1 524287 (by norm_num) (by decide) (by decide) 1048573 h (by decide),
    fun h => F1 676147 (by norm_num) (by decide) (by decide) 1352293 h (by decide)⟩

end OMA.Erdos1052Z11AllSmallThreePresentExtended
