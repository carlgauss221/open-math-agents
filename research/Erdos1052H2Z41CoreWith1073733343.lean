import Erdos1052H2Z41CoreWith33554167

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private prod_factorization_of_subset from Erdos1052H2Z41After4194271
open private even_supplier_multiplier from Erdos1052H2Z41LeafSources

/-- The least-source branch when 1073733343 supplies 33554167. -/
def coreWith1073733343 : Finset ℕ := insert 1073733343 coreWith33554167

private def availableOddFactors : Finset ℕ := {3361, 26407, 166783, 16777183, 2096893, 1073733343}
private def alreadySupplied : Finset ℕ :=
  {3, 7, 13, 127, 163, 1303, 3301, 8191, 131071, 524287, 1048447, 4194271, 33554167}
private def knownSuppliers : Finset ℕ :=
  {5, 13, 1303, 3301, 26407, 166783, 1048447, 2096893, 4194271, 16777183, 33554167, 1073733343}

/-- A rational lower-product cutoff before the finite primality check. -/
theorem additional_prime_bound_with_1073733343 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith1073733343 ⊆ P) :
    ∀ p ∈ P, p ∉ coreWith1073733343 → 68692767521 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (68692767520 : ℚ)) *
      ∏ q ∈ coreWith1073733343, (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith1073733343, coreWith33554167, coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  exact fun p hp hout => Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hCore hcap p hp hout)

private def cofactorChoices : Fin 15 → ℕ :=
  ![1, 3361, 26407, 166783, 2096893, 16777183, 88753927, 560557663, 1073733343, 4404238681,
    7047657373, 55372653451, 56388112063, 349726105219, 443035071481]

private def candidates : Finset ℕ := {448141918207, 451104896503, 699452210437}

-- Entry j * 15 + r is a proper divisor for the in-range case with these exponents.
private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 1 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 397, 5, 0, 79, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 2 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 165397, 653, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23]
  | 3 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 197, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 5]
  | 4 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 151, 28517, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 5 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37987, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19559]
  | 6 => #[0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 151, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 7 => #[0, 0, 0, 0, 0, 0, 0, 29, 7, 283, 947, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 448999]
  | 8 => #[0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17]
  | 9 => #[0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3]
  | 10 => #[0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163]
  | 11 => #[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 149, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 12 => #[0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 13 => #[0, 0, 0, 0, 0, 5, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 14 => #[0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3]
  | 15 => #[0, 0, 0, 0, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 16 => #[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 17 => #[0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 337]
  | 18 => #[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 599, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 19 => #[0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3]
  | 20 => #[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 21 => #[0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 22 => #[0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 223, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31]
  | 23 => #[0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 24 => #[0, 0, 3]
  | 25 => #[0, 13, 23]
  | 26 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 27 => #[0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 28 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 29 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47]
  | 31 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 32 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 33 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 34 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37]
  | 36 => #[3]
  | 37 => #[223]
  | 38 => #[3]
  | 39 => #[7]
  | _ => #[]

private def checkedCell (i : Fin 40) (j : Fin 8) (r : Fin 15) : Bool :=
  let p := 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactorChoices r - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 15 + (r : ℕ)) 0
  if 68692767521 ≤ p ∧ p < 1000000000000 ∧ p ∉ candidates then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (i : Fin 40) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 8).all (fun j => (List.finRange 15).all (fun r => checkedCell i j r))
  else true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem checked_rows (i : Fin 40) : checkedRow i = true := by
  fin_cases i <;> rfl

private theorem checked_prime
    (i : Fin 40) (j : Fin 8) (r : Fin 15) (hi : 0 < (i : ℕ))
    {p : ℕ} (heq : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactorChoices r = p + 1)
    (hlo : 68692767521 ≤ p) (hhi : p < 1000000000000) (hprime : p.Prime) :
    p ∈ candidates := by
  by_contra hnot
  have ht := checked_rows i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hc := ht j (by simp) r (by simp)
  have hband : 68692767521 ≤ p ∧ p < 1000000000000 ∧ p ∉ candidates := ⟨hlo, hhi, hnot⟩
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 15 + (r : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, heq, Nat.add_sub_cancel, if_pos hband] using hc
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hprime

set_option maxRecDepth 16384 in
private theorem checked_cofactors : ∀ D ∈ availableOddFactors.powerset,
    ∏ c ∈ D, c ≤ 500000000000 → ∃ a : Fin 15, cofactorChoices a = ∏ c ∈ D, c := by
  decide

set_option maxHeartbeats 4000000 in
private theorem cases_of_prime_with_factors_in_core {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith1073733343 ⊆ P)
    (hp : p ∈ P) (hOut : p ∉ coreWith1073733343)
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 41 → r ∣ p + 1 → r ∈ coreWith1073733343)
    (hHigh : p < 1000000000000) :
    p = 448141918207 ∨ p = 451104896503 ∨ p = 699452210437 := by
  have hLow := additional_prime_bound_with_1073733343 hP E hCore p hp hOut
  have h2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear * - ho
    omega
  have hpos : 0 < p + 1 := Nat.succ_pos p
  have hp1 : p + 1 ≠ 0 := Nat.ne_of_gt hpos
  have hz : Nat.Prime 41 := by norm_num
  have hctx : ∀ r : ℕ, r.Prime → r ∣ 41 ^ e → r ∈ ({41} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hctx E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hgeometry : ∀ r ∈ coreWith1073733343, r ∈ availableOddFactors ∨ r ∈ alreadySupplied ∨
      r = 5 := by decide
  have hknown : knownSuppliers ⊆ coreWith1073733343 := by decide
  have hprovide : ∀ r ∈ alreadySupplied, ∃ s ∈ knownSuppliers, r ∣ s + 1 := by decide
  let D := (p + 1).primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 41)
  have hD : D ⊆ availableOddFactors := by
    intro r hrD
    obtain ⟨hrF, hr2, hr41⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hd, _⟩ := Nat.mem_primeFactors.mp hrF
    have hrCore := hFactors r hr hr2 hr41 hd
    rcases hgeometry r hrCore with hR | hR | rfl
    · exact hR
    · obtain ⟨s, hs, hsd⟩ := hprovide r hR
      have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp s (hCore (hknown hs)) hd hsd
      have hsCore : p ∈ coreWith1073733343 := by rw [heq]; exact hknown hs
      exact (hOut hsCore).elim
    · exact (h5no p hp hd).elim
  have hsub : (p + 1).primeFactors ⊆ insert 2 (insert 41 D) := by
    intro q hq
    by_cases hq2 : q = 2
    · simp [hq2]
    by_cases hq41 : q = 41
    · simp [hq41]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_filter.mpr ⟨hq, hq2, hq41⟩))))
  have heach : ∀ c ∈ D, (p + 1).factorization c = 1 := by
    intro c hc
    obtain ⟨hcF, hc2, hc41⟩ := Finset.mem_filter.mp hc
    obtain ⟨hcP, hcD, _⟩ := Nat.mem_primeFactors.mp hcF
    have hge : 1 ≤ (p + 1).factorization c :=
      (hcP.pow_dvd_iff_le_factorization hp1).mp (by simpa using hcD)
    have hlt : (p + 1).factorization c < 2 := by
      by_contra! h
      have hdiv := (hcP.pow_dvd_iff_le_factorization hp1).mpr h
      exact F6 c hcP hc2 (Finset.notMem_singleton.mpr hc41) p hp
        (by simpa only [pow_two] using hdiv)
    omega
  have h2D : 2 ∉ insert 41 D := by simp [D]
  have h41D : 41 ∉ D := by simp [D]
  have hprod := prod_factorization_of_subset hp1 hsub
  rw [Finset.prod_insert h2D, Finset.prod_insert h41D, ← mul_assoc] at hprod
  have hpow : ∏ c ∈ D, c ^ (p + 1).factorization c = ∏ c ∈ D, c := by
    apply Finset.prod_congr rfl
    intro c hc
    simp only [heach c hc, pow_one]
  rw [hpow] at hprod
  have h2val : 1 ≤ (p + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp1).mp (by simpa using h2)
  have htwo : 2 ≤ 2 ^ (p + 1).factorization 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h2val
  have h41ge : 1 ≤ 41 ^ (p + 1).factorization 41 := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hbound : 2 * (∏ c ∈ D, c) ≤ p + 1 := by
    rw [← hprod]
    exact Nat.mul_le_mul (by simpa only [Nat.mul_one] using Nat.mul_le_mul htwo h41ge) le_rfl
  have hdBound : ∏ c ∈ D, c ≤ 500000000000 := by
    clear * - hbound hHigh
    omega
  obtain ⟨a, ha⟩ := checked_cofactors D (Finset.mem_powerset.mpr hD) hdBound
  have factor_exp_lt {r j : ℕ} (hr : r.Prime) (hlim : 1000000000000 < r ^ j) :
      (p + 1).factorization r < j := by
    by_contra! hj
    have hdv : r ^ j ∣ p + 1 := (hr.pow_dvd_iff_le_factorization hp1).mpr hj
    have hle := Nat.le_of_dvd hpos hdv
    clear * - hle hlim hHigh
    omega
  let i : Fin 40 := ⟨(p + 1).factorization 2, factor_exp_lt Nat.prime_two (by decide)⟩
  let j : Fin 8 := ⟨(p + 1).factorization 41, factor_exp_lt hz (by decide)⟩
  have heq : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactorChoices a = p + 1 := by
    simpa only [i, j, ha] using hprod
  have hcases := checked_prime i j a h2val heq hLow hHigh (hP p hp).1
  simpa only [candidates, Finset.mem_insert, Finset.mem_singleton] using hcases

/-- Outside the 1073733343 core, all simple primes are at least 448141918207. -/
theorem additional_prime_ge_448141918207_of_1073733343 {m e x : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith1073733343 ⊆ P)
    (hx : x ∈ P) (hxOut : x ∉ coreWith1073733343) : 448141918207 ≤ x := by
  classical
  by_contra! hxsmall
  let R := P.filter (fun r => r ∉ coreWith1073733343)
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx, hxOut⟩
  let p := R.min' ⟨x, hxR⟩
  obtain ⟨hp, hOut⟩ := Finset.mem_filter.mp (Finset.min'_mem R ⟨x, hxR⟩)
  have hmin (q : ℕ) (hq : q ∈ P) (hqOut : q ∉ coreWith1073733343) : p ≤ q :=
    Finset.min'_le R q (Finset.mem_filter.mpr ⟨hq, hqOut⟩)
  have hpSmall := (hmin x hx hxOut).trans_lt hxsmall
  have hz : Nat.Prime 41 := by norm_num
  have hctx : ∀ r : ℕ, r.Prime → r ∣ 41 ^ e → r ∈ ({41} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hctx E
  have hFactors (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr41 : r ≠ 41)
      (hd : r ∣ p + 1) : r ∈ coreWith1073733343 := by
    by_contra hnot
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hd
    have htwo := two_mul_le hr hr2 (hP p hp).1 (hP p hp).2 hd
    have hle := hmin r hrP hnot
    have hprime := hr.two_le
    omega
  have hcases := cases_of_prime_with_factors_in_core hP E hm hCore hp hOut hFactors
    (hpSmall.trans (by decide))
  omega

/-- Every simple prime outside the 1073733343 core and below 10^12 has one
of three values. An outside odd factor of p + 1 would give a composite. -/
theorem additional_prime_cases_of_1073733343 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith1073733343 ⊆ P)
    (hp : p ∈ P) (hOut : p ∉ coreWith1073733343) (hHigh : p < 1000000000000) :
    p = 448141918207 ∨ p = 451104896503 ∨ p = 699452210437 := by
  have hz : Nat.Prime 41 := by norm_num
  have hctx : ∀ r : ℕ, r.Prime → r ∣ 41 ^ e → r ∈ ({41} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hctx E
  by_cases hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 41 → r ∣ p + 1 → r ∈ coreWith1073733343
  · exact cases_of_prime_with_factors_in_core hP E hm hCore hp hOut hFactors hHigh
  push Not at hFactors
  obtain ⟨r, hr, hr2, hr41, hd, hrOut⟩ := hFactors
  have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hd
  have hrLo := additional_prime_ge_448141918207_of_1073733343 hP E hm hCore hrP hrOut
  have hrOdd : ¬ 2 ∣ r :=
    fun h => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
  obtain ⟨t, htpos, hmul⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 hrOdd hd
  have ht : t = 1 := by
    by_contra hne
    have ht2 : 2 ≤ t := by omega
    have hle := Nat.mul_le_mul_left (2 * r) ht2
    clear * - hle hmul hrLo hHigh
    omega
  rw [ht, mul_one] at hmul
  have hrHi : r ≤ 500000000000 := by omega
  have hrFactors (s : ℕ) (hs : s.Prime) (hs2 : s ≠ 2) (hs41 : s ≠ 41)
      (hsd : s ∣ r + 1) : s ∈ coreWith1073733343 := by
    by_contra hsOut
    have hsP := F1 s hs hs2 (Finset.notMem_singleton.mpr hs41) r hrP hsd
    have hsLo := additional_prime_ge_448141918207_of_1073733343 hP E hm hCore hsP hsOut
    have hsLe := two_mul_le hs hs2 hr hr2 hsd
    omega
  rcases cases_of_prime_with_factors_in_core hP E hm hCore hrP hrOut hrFactors
      (hrHi.trans_lt (by decide)) with rfl | rfl | rfl
  · have hpEq : p = 896283836413 := by omega
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 896283836413) (by decide) (by decide)
      (hpEq ▸ (hP p hp).1)).elim
  · have hpEq : p = 902209793005 := by omega
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 902209793005) (by decide) (by decide)
      (hpEq ▸ (hP p hp).1)).elim
  · omega

/-- A simple source of either 26407 or 1073733343 in the 1073733343
branch is at least 10^12. -/
theorem supplier_bound_26407_or_1073733343_with_1073733343 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith1073733343 ⊆ P) (hp : p ∈ P)
    (hd : 26407 ∣ p + 1 ∨ 1073733343 ∣ p + 1) : 1000000000000 ≤ p := by
  by_contra! hsmall
  have hnone : ∀ q ∈ coreWith1073733343, ¬ (26407 ∣ q + 1 ∨ 1073733343 ∣ q + 1) := by decide
  have hOut : p ∉ coreWith1073733343 := fun h => hnone p h hd
  rcases additional_prime_cases_of_1073733343 hP E hm hCore hp hOut hsmall with rfl | rfl | rfl <;>
    norm_num at hd

end OMA.Erdos1052Z41With26407
