import Erdos1052Z11Without240283
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallWithout240283

open scoped BigOperators
open OMA.Erdos1052Z11Without240283
  (core required_core_addition_of_balance additional_ge_22890_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_mul_le prod_primeFactors_pow_self kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one
  from Erdos1052Z11Branch223Support

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def cofactors : List ℕ := [1, 43, 127, 241, 1783, 1933, 5461, 10363, 30607, 76669, 83119, 226441, 245491]

private def cofactor (i j k l t : ℕ) : ℕ := 43 ^ i * 127 ^ j * 241 ^ k * 1783 ^ l * 1933 ^ t

private theorem checked_cofactors :
    (List.range 2).all (fun i => (List.range 2).all (fun j =>
      (List.range 2).all (fun k => (List.range 2).all (fun l =>
        (List.range 2).all (fun t =>
          decide (260000 < cofactor i j k l t ∨ cofactor i j k l t ∈ cofactors)))))) = true := by
  decide +kernel

private theorem cofactor_mem {i j k l t : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1)
    (hl : l ≤ 1) (ht : t ≤ 1) (hb : cofactor i j k l t ≤ 260000) :
    cofactor i j k l t ∈ cofactors := by
  have h₁ := List.all_eq_true.mp checked_cofactors i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h₃ := List.all_eq_true.mp h₂ k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h₄ := List.all_eq_true.mp h₃ l (List.mem_range.mpr (Nat.lt_succ_of_le hl))
  have h₅ := List.all_eq_true.mp h₄ t (List.mem_range.mpr (Nat.lt_succ_of_le ht))
  exact (of_decide_eq_true h₅).resolve_left (not_lt_of_ge hb)

private theorem shape_of_supported_successor {p : ℕ}
    (hlarge : p < 260000)
    (support : (p + 1).primeFactors ⊆ ({2, 11, 43, 127, 241, 1783, 1933} : Finset ℕ))
    (squarefree : ∀ q ∈ ({43, 127, 241, 1783, 1933} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 17, ∃ b ≤ 5, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hpos : 0 < x := by dsimp [x]; omega
  have hbound : x ≤ 260000 := by dsimp [x]; omega
  let S : Finset ℕ := {2, 11, 43, 127, 241, 1783, 1933}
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
      _ = x := prod_primeFactors_pow_self hpos.ne'
  have small (q : ℕ) (hq : q.Prime) (hqS : q ∈ ({43, 127, 241, 1783, 1933} : Finset ℕ)) :
      x.factorization q ≤ 1 := by
    by_contra! h
    have hd := (hq.pow_dvd_iff_le_factorization hpos.ne').mpr h
    exact squarefree q hqS (by simpa only [pow_two] using hd)
  let c := cofactor (x.factorization 43) (x.factorization 127) (x.factorization 241)
    (x.factorization 1783) (x.factorization 1933)
  have hexpand : ∏ q ∈ S, q ^ x.factorization q =
      2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c := by
    dsimp only [S, c, cofactor]
    rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({11, 43, 127, 241, 1783, 1933} : Finset ℕ)),
      Finset.prod_insert (by decide : (11 : ℕ) ∉ ({43, 127, 241, 1783, 1933} : Finset ℕ)),
      Finset.prod_insert (by decide : (43 : ℕ) ∉ ({127, 241, 1783, 1933} : Finset ℕ)),
      Finset.prod_insert (by decide : (127 : ℕ) ∉ ({241, 1783, 1933} : Finset ℕ)),
      Finset.prod_insert (by decide : (241 : ℕ) ∉ ({1783, 1933} : Finset ℕ)),
      Finset.prod_insert (by decide : (1783 : ℕ) ∉ ({1933} : Finset ℕ)),
      Finset.prod_singleton]
    simp only [mul_assoc]
  have hform : 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c = x :=
    hexpand.symm.trans hprod
  have hcb : c ≤ 260000 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := hform
    _ ≤ 260000 := hbound
  have ha : x.factorization 2 ≤ 17 :=
    factorization_le_of_lt_power hpos Nat.prime_two (hbound.trans_lt (by decide))
  have hb : x.factorization 11 ≤ 5 :=
    factorization_le_of_lt_power hpos (by decide) (hbound.trans_lt (by decide))
  refine ⟨x.factorization 2, ha, x.factorization 11, hb, c, ?_, hform⟩
  exact cofactor_mem (small 43 (by norm_num) (by decide)) (small 127 (by norm_num) (by decide))
    (small 241 (by norm_num) (by decide)) (small 1783 (by norm_num) (by decide))
    (small 1933 (by norm_num) (by decide)) hcb

def candidates : Finset ℕ := {30271, 58321, 82903, 117127, 131071, 153337, 166237, 228223}

private def compositeWitness : ℕ → ℕ
  | 28527 => 3
  | 29160 => 2
  | 29281 => 7
  | 30606 => 2
  | 30733 => 73
  | 30847 => 109
  | 30927 => 3
  | 30975 => 3
  | 32511 => 3
  | 32767 => 7
  | 39225 => 3
  | 41451 => 3
  | 41623 => 107
  | 42415 => 5
  | 42525 => 3
  | 42591 => 3
  | 43687 => 7
  | 44031 => 3
  | 44703 => 3
  | 45055 => 5
  | 57055 => 5
  | 57232 => 2
  | 58563 => 3
  | 60070 => 2
  | 60543 => 3
  | 61213 => 41
  | 61467 => 3
  | 61695 => 3
  | 61855 => 5
  | 61951 => 41
  | 65023 => 7
  | 65535 => 3
  | 76668 => 2
  | 78451 => 19
  | 83118 => 2
  | 83247 => 3
  | 84831 => 3
  | 85051 => 17
  | 85183 => 7
  | 87375 => 3
  | 88063 => 83
  | 89407 => 29
  | 90111 => 3
  | 113992 => 2
  | 114111 => 3
  | 114465 => 3
  | 116643 => 3
  | 120141 => 3
  | 121087 => 19
  | 122427 => 3
  | 122935 => 5
  | 123391 => 163
  | 123711 => 3
  | 123903 => 3
  | 130047 => 3
  | 156903 => 3
  | 161050 => 2
  | 165807 => 3
  | 166495 => 5
  | 169036 => 2
  | 169663 => 13
  | 170103 => 3
  | 170367 => 3
  | 174751 => 37
  | 176127 => 3
  | 178815 => 3
  | 180223 => 229
  | 215742 => 2
  | 226440 => 2
  | 227985 => 3
  | 228931 => 19
  | 233287 => 79
  | 233892 => 2
  | 234255 => 3
  | 242175 => 3
  | 244855 => 5
  | 245490 => 2
  | 245871 => 3
  | 246783 => 3
  | 247423 => 11
  | 247807 => 7
  | _ => 0

private def checked (p : ℕ) : Bool :=
  if 22890 ≤ p ∧ p < 260000 ∧ p ≠ 240283 ∧ p ∉ candidates then
    let d := compositeWitness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked_rows :
    (List.range 18).all (fun a =>
      (List.range 6).all (fun b => cofactors.all (fun c => checked (2 ^ a * 11 ^ b * c - 1)))) =
    true := by decide +kernel

private theorem candidate_of_shape {p a b c : ℕ}
    (hp : p.Prime) (hlo : 22890 ≤ p) (hhi : p < 260000) (hn : p ≠ 240283)
    (ha : a ≤ 17) (hb : b ≤ 5) (hc : c ∈ cofactors) (h : 2 ^ a * 11 ^ b * c = p + 1) :
    p ∈ candidates := by
  by_contra hne
  have ha' := List.all_eq_true.mp checked_rows a (List.mem_range.mpr (Nat.lt_succ_of_le ha))
  have hb' := List.all_eq_true.mp ha' b (List.mem_range.mpr (Nat.lt_succ_of_le hb))
  have row := List.all_eq_true.mp hb' c hc
  have heq : 2 ^ a * 11 ^ b * c - 1 = p := by rw [h, Nat.add_sub_cancel]
  rw [heq] at row
  have hcond := And.intro hlo (And.intro hhi (And.intro hn hne))
  have hD := of_decide_eq_true (by simpa only [checked, if_pos hcond] using row)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- In the branch with 1783 present and 240283 absent, the least simple prime
outside the core belongs to the explicit eight-element candidate set. -/
theorem candidate_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm14 : 14 ≤ m) (he6 : 6 ≤ e)
    (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he4 : e % 4 = 2)
    (h13 : 13 ∉ P) (h127 : 127 ∈ P) (h223 : 223 ∈ P) (h241 : 241 ∈ P)
    (h1783 : 1783 ∈ P) (h1933 : 1933 ∈ P) (h240283 : 240283 ∉ P) :
    core ⊆ P ∧ ∃ p ∈ P, p ∈ candidates ∧ ∀ q ∈ P, q ∉ core → p ≤ q := by
  classical
  obtain ⟨hC, w, hwP, hwOut, hwHi⟩ := required_core_addition_of_balance
    hP E hm14 he6 hm4 hm28 he4 h13 h127 h223 h241 h1783 h1933 h240283
  have hExists : ∃ p, p ∈ P ∧ p ∉ core := ⟨w, hwP, hwOut⟩
  let p := Nat.find hExists
  have hp : p ∈ P := (Nat.find_spec hExists).1
  have hOut : p ∉ core := (Nat.find_spec hExists).2
  have hMin : ∀ q ∈ P, q ∉ core → p ≤ q := fun q hq hOut => Nat.find_min' hExists ⟨hq, hOut⟩
  have hHi := (hMin w hwP hwOut).trans_lt hwHi
  have hLo := additional_ge_22890_of_balance hP E hC hp hOut
  have hNot240283 : p ≠ 240283 := fun eq => h240283 (eq ▸ hp)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm4
  have hSupport : (p + 1).primeFactors ⊆ ({2, 11, 43, 127, 241, 1783, 1933} : Finset ℕ) := by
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
    have hqC : q ∈ core := by
      by_contra hqOut
      exact (not_lt_of_ge (hMin q hqP hqOut)) hqLt
    have hqCases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
        q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 ∨ q = 1783 ∨ q = 1933 := by
      simpa [core] using hqC
    have uniq (r : ℕ) (hr : r ∈ core) (hdr : q ∣ r + 1) : False :=
      hOut (F3 q hqPrime hq2 (by simpa using hq11) p hp r (hC hr) hqd hdr ▸ hr)
    rcases hqCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact (hOut (h3 p hp hqd ▸ (by decide : 5 ∈ core))).elim
    · exact (h5 p hp hqd).elim
    · exact (uniq 223 (by decide) (by decide)).elim
    · exact (uniq 61 (by decide) (by decide)).elim
    · decide
    · exact (F8 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hqd).elim
    · decide
    · exact (uniq 1783 (by decide) (by decide)).elim
    · decide
    · exact (uniq 1933 (by decide) (by decide)).elim
    · decide
    · decide
  have hSq : ∀ q ∈ ({43, 127, 241, 1783, 1933} : Finset ℕ), ¬ q * q ∣ p + 1 := by
    intro q hq
    have hqCases : q = 43 ∨ q = 127 ∨ q = 241 ∨ q = 1783 ∨ q = 1933 := by simpa using hq
    rcases hqCases with rfl | rfl | rfl | rfl | rfl <;>
      exact F6 _ (by norm_num) (by decide) (by decide) p hp
  obtain ⟨a, ha, b, hb, c, hc, hform⟩ := shape_of_supported_successor hHi hSupport hSq
  exact ⟨hC, p, hp, candidate_of_shape (hP p hp).1 hLo hHi hNot240283 ha hb hc hform, hMin⟩

/-- The branch with 1783 present and 240283 absent forces one of eight
additional simple divisors, together with 43. -/
theorem required_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n) :
    43 ∣ n ∧ ∃ p ∈ candidates, p ∣ n := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  obtain ⟨hC, p, hp, hc, _⟩ := candidate_of_balance hP E hm14 he6 hm4 hm28 he4
    (fun hp => h13 (hpd hp)) (hmem (by decide) (by decide) (by decide) h127)
    (hmem (by decide) (by decide) (by decide) h223)
    (hmem (by decide) (by decide) (by decide) h241)
    (hmem (by decide) (by decide) (by decide) h1783)
    (hmem (by decide) (by decide) (by decide) h1933)
    (fun hp => h240283 (hpd hp))
  exact ⟨hpd (hC (by decide : 43 ∈ core)), p, hc, hpd hp⟩

end OMA.Erdos1052Z11SmallWithout240283
