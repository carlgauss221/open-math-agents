import Erdos1052Z11After1048573At493567Third
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NextCandidatesAfter1331923

open scoped BigOperators
open OMA.Erdos1052Z11After1048573At493567Third
  (core extendedCore required_1331923_of_balance further_prime_lt_8800000_of_balance
    further_ge_1579970_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one
  from Erdos1052Z11Branch223Support

set_option maxRecDepth 25000
set_option maxHeartbeats 4500000

private def cofactors : List ℕ := [1, 127, 1933, 228223, 245491, 493567, 1048573, 1331923]

private def cofactor (i j k l t u : ℕ) : ℕ :=
  127 ^ i * 1933 ^ j * 228223 ^ k * 493567 ^ l * 1048573 ^ t * 1331923 ^ u

private theorem checked_cofactors :
  (List.range 2).all (fun i =>
    (List.range 2).all (fun j =>
    (List.range 2).all (fun k =>
    (List.range 2).all (fun l =>
    (List.range 2).all (fun t =>
    (List.range 2).all (fun u =>
      decide (8800000 < cofactor i j k l t u ∨ cofactor i j k l t u ∈ cofactors))))))) = true := by
  decide +kernel

private theorem cofactor_mem {i j k l t u : ℕ}
    (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) (hl : l ≤ 1) (ht : t ≤ 1) (hu : u ≤ 1)
    (hb : cofactor i j k l t u ≤ 8800000) : cofactor i j k l t u ∈ cofactors := by
  have h1 := List.all_eq_true.mp checked_cofactors i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h3 := List.all_eq_true.mp h2 k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h4 := List.all_eq_true.mp h3 l (List.mem_range.mpr (Nat.lt_succ_of_le hl))
  have h5 := List.all_eq_true.mp h4 t (List.mem_range.mpr (Nat.lt_succ_of_le ht))
  have h6 := List.all_eq_true.mp h5 u (List.mem_range.mpr (Nat.lt_succ_of_le hu))
  exact (of_decide_eq_true h6).resolve_left (not_lt_of_ge hb)

private theorem shape_of_supported_successor {p : ℕ}
    (hlarge : p < 8800000)
    (hSupport : (p + 1).primeFactors ⊆ ({2, 11, 127, 1933, 228223, 493567, 1048573, 1331923} : Finset ℕ))
    (hPrimes : ∀ q ∈ ({127, 1933, 228223, 493567, 1048573, 1331923} : Finset ℕ), q.Prime)
    (hSq : ∀ q ∈ ({127, 1933, 228223, 493567, 1048573, 1331923} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 23, ∃ b ≤ 6, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hx : 0 < x := by dsimp [x]; omega
  have hbnd : x ≤ 8800000 := by dsimp [x]; omega
  let S : Finset ℕ := {2, 11, 127, 1933, 228223, 493567, 1048573, 1331923}
  have hprod : ∏ q ∈ S, q ^ x.factorization q = x := by
    calc
      _ = ∏ q ∈ x.primeFactors, q ^ x.factorization q := by
        symm
        apply Finset.prod_subset hSupport
        intro q _ hq
        have hz : x.factorization q = 0 := by
          by_contra hn
          exact hq (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hn)
        simp [hz]
      _ = x := prod_primeFactors_pow_self hx.ne'
  have small (q : ℕ) (hq : q ∈ ({127, 1933, 228223, 493567, 1048573, 1331923} : Finset ℕ)) :
      x.factorization q ≤ 1 := by
    by_contra! h
    have hd := ((hPrimes q hq).pow_dvd_iff_le_factorization hx.ne').mpr h
    exact hSq q hq (by simpa only [pow_two] using hd)
  let c := cofactor (x.factorization 127) (x.factorization 1933) (x.factorization 228223)
    (x.factorization 493567) (x.factorization 1048573) (x.factorization 1331923)
  have hexpand : ∏ q ∈ S, q ^ x.factorization q =
      2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c := by
    dsimp only [S, c, cofactor]
    rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({11, 127, 1933, 228223, 493567, 1048573, 1331923} : Finset ℕ)),
      Finset.prod_insert (by decide : (11 : ℕ) ∉ ({127, 1933, 228223, 493567, 1048573, 1331923} : Finset ℕ)),
      Finset.prod_insert (by decide : (127 : ℕ) ∉ ({1933, 228223, 493567, 1048573, 1331923} : Finset ℕ)),
      Finset.prod_insert (by decide : (1933 : ℕ) ∉ ({228223, 493567, 1048573, 1331923} : Finset ℕ)),
      Finset.prod_insert (by decide : (228223 : ℕ) ∉ ({493567, 1048573, 1331923} : Finset ℕ)),
      Finset.prod_insert (by decide : (493567 : ℕ) ∉ ({1048573, 1331923} : Finset ℕ)),
      Finset.prod_insert (by decide : (1048573 : ℕ) ∉ ({1331923} : Finset ℕ)),
      Finset.prod_singleton]
    simp only [mul_assoc]
  have hform : 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c = x := hexpand.symm.trans hprod
  have hcb : c ≤ 8800000 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := hform
    _ ≤ 8800000 := hbnd
  have ha : x.factorization 2 ≤ 23 :=
    factorization_le_of_lt_power hx Nat.prime_two (hbnd.trans_lt (by decide))
  have hb : x.factorization 11 ≤ 6 :=
    factorization_le_of_lt_power hx (by decide) (hbnd.trans_lt (by decide))
  refine ⟨x.factorization 2, ha, x.factorization 11, hb, c, ?_, hform⟩
  exact cofactor_mem (small 127 (by decide)) (small 1933 (by decide))
    (small 228223 (by decide)) (small 493567 (by decide)) (small 1048573 (by decide))
    (small 1331923 (by decide)) hcb

def candidates : Finset ℕ := {2704591, 5722111, 7496191, 7855711}

private def compositeWitness : ℕ → ℕ
  | 1771560 => 2
  | 1825783 => 17
  | 1859406 => 2
  | 1871143 => 331
  | 1874047 => 7
  | 1963927 => 7
  | 1966975 => 5
  | 1974267 => 3
  | 1979391 => 3
  | 1982463 => 3
  | 2080767 => 3
  | 2097145 => 5
  | 2097151 => 7
  | 2510452 => 2
  | 2572822 => 2
  | 2576815 => 5
  | 2663845 => 5
  | 2700400 => 2
  | 2721663 => 3
  | 2725887 => 3
  | 2861055 => 3
  | 2883583 => 743
  | 3543121 => 457
  | 3651567 => 3
  | 3718813 => 7
  | 3742287 => 3
  | 3748095 => 3
  | 3927855 => 3
  | 3933951 => 3
  | 3948535 => 5
  | 3958783 => 19
  | 3964927 => 17
  | 4161535 => 5
  | 4194291 => 3
  | 4194303 => 3
  | 5020905 => 3
  | 5145645 => 3
  | 5153631 => 3
  | 5327691 => 3
  | 5400801 => 3
  | 5409183 => 3
  | 5429236 => 2
  | 5443327 => 43
  | 5451775 => 5
  | 5767167 => 3
  | 7086243 => 3
  | 7303135 => 5
  | 7437627 => 3
  | 7484575 => 5
  | 7867903 => 29
  | 7897071 => 3
  | 7917567 => 3
  | 7929855 => 3
  | 8323071 => 3
  | 8388583 => 7
  | 8388607 => 47
  | _ => 0

private def checked (p : ℕ) : Bool :=
  if 1579970 ≤ p ∧ p < 8800000 ∧ p ∉ candidates then
    let d := compositeWitness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checked_power (a : ℕ) : Bool :=
  (List.range 7).all (fun b => cofactors.all (fun c => checked (2 ^ a * 11 ^ b * c - 1)))

private theorem verified (a : Fin 24) : checked_power a = true := by
  fin_cases a <;> decide +kernel

private theorem candidate_of_shape {p a b c : ℕ}
    (hp : p.Prime) (hlo : 1579970 ≤ p) (hhi : p < 8800000)
    (ha : a ≤ 23) (hb : b ≤ 6) (hc : c ∈ cofactors) (hf : 2 ^ a * 11 ^ b * c = p + 1) :
    p ∈ candidates := by
  by_contra hne
  have ha' : checked_power a = true := verified ⟨a, by omega⟩
  unfold checked_power at ha'
  have hb' := List.all_eq_true.mp ha' b (List.mem_range.mpr (by omega))
  have row := List.all_eq_true.mp hb' c hc
  have heq : 2 ^ a * 11 ^ b * c - 1 = p := by rw [hf, Nat.add_sub_cancel]
  rw [heq] at row
  have hcond : 1579970 ≤ p ∧ p < 8800000 ∧ p ∉ candidates :=
    ⟨hlo, hhi, hne⟩
  have hD := of_decide_eq_true (by simpa only [checked, if_pos hcond] using row)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- In the subcase with 1048573 present, the least simple divisor
outside the 18-prime core has one of four exact values. -/
theorem least_additional_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (h13 : 13 ∉ P) (hC : core ⊆ P)
    (hThird : ∀ q ∈ P, q ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core →
      q ≠ 228223 → 493567 ≤ q) :
    ∃ p ∈ P, p ∉ extendedCore ∧ p ∈ candidates ∧ ∀ q ∈ P, q ∉ extendedCore → p ≤ q := by
  classical
  have h1331923 := required_1331923_of_balance hP E hm4 he4 h13 hC hThird
  have hCore18 : extendedCore ⊆ P := Finset.insert_subset h1331923 hC
  obtain ⟨r, hr, hrOut, hrHi⟩ := further_prime_lt_8800000_of_balance hP E hm4 he4 h13 hC hThird
  have existsOutside : ∃ p, p ∈ P ∧ p ∉ extendedCore := ⟨r, hr, hrOut⟩
  let p := Nat.find existsOutside
  have hp : p ∈ P := (Nat.find_spec existsOutside).1
  have hpOut : p ∉ extendedCore := (Nat.find_spec existsOutside).2
  have hMin (q : ℕ) (hq : q ∈ P) (hout : q ∉ extendedCore) : p ≤ q :=
    Nat.find_min' existsOutside ⟨hq, hout⟩
  have hpHi := (hMin r hr hrOut).trans_lt hrHi
  have hpLo := further_ge_1579970_of_balance hP E hC h1331923 hp hpOut
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm4
  have hSupport : (p + 1).primeFactors ⊆ ({2, 11, 127, 1933, 228223, 493567, 1048573, 1331923} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqPrime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hq2 : q = 2
    · subst q
      decide
    by_cases hq11 : q = 11
    · subst q
      decide
    have hqP := F1 q hqPrime hq2 (by simpa using hq11) p hp hqd
    have hqLt : q < p := by
      have hTwo := two_mul_le hqPrime hq2 (hP p hp).1 (hP p hp).2 hqd
      have := hqPrime.two_le
      omega
    have hqC : q ∈ extendedCore := by
      by_contra hqOut
      exact (not_lt_of_ge (hMin q hqP hqOut)) hqLt
    have uniq (r : ℕ) (hr : r ∈ extendedCore) (hdr : q ∣ r + 1) : False :=
      hpOut (F3 q hqPrime hq2 (by simpa using hq11) p hp r (hCore18 hr) hqd hdr ▸ hr)
    simp only [extendedCore, core, OMA.Erdos1052Z11After493567Third.core,
      OMA.Erdos1052Z11SourceCutsAt30271Minimum.core, OMA.Erdos1052Z11Without240283.core,
      Finset.mem_insert, Finset.mem_singleton] at hqC
    rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact (uniq 1048573 (by decide) (by decide)).elim
    · decide
    · decide
    · exact (uniq 1331923 (by decide) (by decide)).elim
    · exact (hpOut (h3 p hp hqd ▸ (by decide : 5 ∈ extendedCore))).elim
    · exact (h5 p hp hqd).elim
    · exact (uniq 223 (by decide) (by decide)).elim
    · exact (uniq 61 (by decide) (by decide)).elim
    · exact (uniq 30271 (by decide) (by decide)).elim
    · exact (F8 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hqd).elim
    · decide
    · exact (uniq 1783 (by decide) (by decide)).elim
    · exact (uniq 493567 (by decide) (by decide)).elim
    · exact (uniq 1933 (by decide) (by decide)).elim
    · exact (uniq 228223 (by decide) (by decide)).elim
    · decide
  have hOddSubset : ({127, 1933, 228223, 493567, 1048573, 1331923} : Finset ℕ) ⊆ extendedCore := by decide
  have hPrimes (q : ℕ) (hq : q ∈ ({127, 1933, 228223, 493567, 1048573, 1331923} : Finset ℕ)) : q.Prime :=
    (hP q (hCore18 (hOddSubset hq))).1
  have hSq (q : ℕ) (hq : q ∈ ({127, 1933, 228223, 493567, 1048573, 1331923} : Finset ℕ)) : ¬ q * q ∣ p + 1 := by
    have hq2 := (hP q (hCore18 (hOddSubset hq))).2
    have hq11 : q ∉ ({11} : Finset ℕ) := by
      intro hbad
      rw [Finset.mem_singleton.mp hbad] at hq
      exact (by decide : 11 ∉ ({127, 1933, 228223, 493567, 1048573, 1331923} : Finset ℕ)) hq
    exact F6 q (hPrimes q hq) hq2 hq11 p hp
  obtain ⟨a, ha, b, hb, c, hc, hshape⟩ :=
    shape_of_supported_successor hpHi hSupport hPrimes hSq
  exact ⟨p, hp, hpOut, candidate_of_shape (hP p hp).1 hpLo hpHi ha hb hc hshape, hMin⟩

end OMA.Erdos1052Z11NextCandidatesAfter1331923
