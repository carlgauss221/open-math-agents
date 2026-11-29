import Erdos1052H2Z41Source33554167

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open private even_supplier_multiplier from Erdos1052H2Z41LeafSources

/-- The core with 5502883387 supplying 33554167 and 1420485343 supplying 26407.
The Boolean parameters record the presence of 28194111487 and 45979404571. -/
def coreWith5502883387And1420485343 (has28194111487 has45979404571 : Bool) : Finset ℕ :=
  let core := insert 5502883387 (insert 1420485343 coreWith33554167)
  let with3361Source := if has28194111487 then insert 28194111487 core else core
  if has45979404571 then insert 45979404571 with3361Source else with3361Source

def unassignedWith5502883387And1420485343 (has28194111487 has45979404571 : Bool) : Finset ℕ :=
  insert (if has28194111487 then 28194111487 else 3361)
    (insert (if has45979404571 then 45979404571 else 166783) {16777183, 2096893, 1420485343, 5502883387})

private def lowerCutoff (b c : Bool) : ℕ :=
  if b then (if c then 337542826887 else 40467062727)
  else if c then 26020669762 else 16616856486

/-- With both small sources present there is no further prime below 10^12.
The other three configurations have cutoff 176092268383. -/
def cutoffWith5502883387And1420485343 (b c : Bool) : ℕ :=
  if b && c then 1000000000000 else 176092268383

private theorem exact_lower_cutoff {m e p : ℕ} {P : Finset ℕ} (b c : Bool)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith5502883387And1420485343 b c ⊆ P)
    (hp : p ∈ P) (hout : p ∉ coreWith5502883387And1420485343 b c) : lowerCutoff b c ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / ((lowerCutoff b c - 1 : ℕ) : ℚ)) *
      ∏ q ∈ coreWith5502883387And1420485343 b c, (1 + 1 / (q : ℚ)) := by
    cases b <;> cases c <;> norm_num [lowerCutoff, coreWith5502883387And1420485343,
      coreWith33554167, coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  have hpos : 1 ≤ lowerCutoff b c := by cases b <;> cases c <;> decide
  have hlt := OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hCore hcap p hp hout
  omega

private theorem classify_core (b c : Bool) : ∀ r ∈ coreWith5502883387And1420485343 b c,
    r ∈ unassignedWith5502883387And1420485343 b c ∨ r = 5 ∨
    ∃ u ∈ coreWith5502883387And1420485343 b c, r ∣ u + 1 := by
  cases b <;> cases c <;> decide

private def cofactors (b c : Bool) : Finset ℕ :=
  if b then
    if c then {1, 2096893, 16777183, 1420485343, 5502883387, 28194111487, 45979404571}
    else {1, 166783, 2096893, 16777183, 1420485343, 5502883387, 28194111487, 349726105219}
  else
    if c then {1, 3361, 2096893, 16777183, 1420485343, 5502883387, 7047657373, 45979404571, 56388112063}
    else {1, 3361, 166783, 2096893, 16777183, 560557663, 1420485343, 5502883387,
      7047657373, 56388112063, 349726105219}

private def cofactorChoice : Fin 13 → ℕ :=
  ![1, 3361, 166783, 2096893, 16777183, 560557663, 1420485343, 5502883387, 7047657373,
    28194111487, 45979404571, 56388112063, 349726105219]

set_option maxRecDepth 16384 in
private theorem cofactors_complete (b c : Bool) :
    ∀ D ∈ (unassignedWith5502883387And1420485343 b c).powerset,
    ∏ r ∈ D, r ≤ 500000000000 →
      ∃ a : Fin 13, cofactorChoice a = ∏ r ∈ D, r ∧ cofactorChoice a ∈ cofactors b c := by
  cases b <;> cases c <;> decide

private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 1 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 33563, 1091, 5, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 2 => #[0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 165397, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23]
  | 3 => #[0, 0, 0, 0, 0, 0, 0, 5, 7, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 4 => #[0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 277, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 5 => #[0, 0, 0, 0, 0, 5, 5, 0, 0, 241, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19559]
  | 6 => #[0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 7 => #[0, 0, 0, 0, 0, 29, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29201, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 448999]
  | 8 => #[0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 73, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 9 => #[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 10 => #[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163]
  | 11 => #[0, 0, 0, 0, 33773, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 12 => #[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 431, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 13 => #[0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 14 => #[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 15 => #[0, 0, 0, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 16 => #[0, 0, 0, 3]
  | 17 => #[0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 337]
  | 18 => #[0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 19 => #[0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 20 => #[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 21 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 23 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 24 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 25 => #[0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 193]
  | 26 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 28 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 29 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47]
  | 30 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 107687]
  | 31 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 33 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 34 => #[3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37]
  | 35 => #[31]
  | 36 => #[3]
  | 37 => #[223]
  | 39 => #[7]
  | _ => #[]

private def checkedCell (b c : Bool) (i : Fin 40) (j : Fin 8) (r : Fin 13) : Bool :=
  let p := 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactorChoice r - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 13 + (r : ℕ)) 0
  if cofactorChoice r ∈ cofactors b c ∧ lowerCutoff b c ≤ p ∧
      p < cutoffWith5502883387And1420485343 b c ∧ p ≠ 28194111487 ∧ p ≠ 45979404571 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (b c : Bool) (i : Fin 40) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 8).all (fun j => (List.finRange 13).all (fun r => checkedCell b c i j r))
  else true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem checked_rows (b c : Bool) (i : Fin 40) : checkedRow b c i = true := by
  cases b <;> cases c <;> fin_cases i <;> rfl

private theorem checked_prime (b c : Bool) (i : Fin 40) (j : Fin 8) (a : Fin 13)
    (hi : 0 < (i : ℕ)) {p : ℕ} (heq : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactorChoice a = p + 1)
    (ha : cofactorChoice a ∈ cofactors b c) (hlo : lowerCutoff b c ≤ p)
    (hhi : p < cutoffWith5502883387And1420485343 b c) (hp : p.Prime) :
    p = 28194111487 ∨ p = 45979404571 := by
  by_contra! hn
  have ht := checked_rows b c i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hc := ht j (by simp) a (by simp)
  have hband : cofactorChoice a ∈ cofactors b c ∧ lowerCutoff b c ≤ p ∧
      p < cutoffWith5502883387And1420485343 b c ∧ p ≠ 28194111487 ∧ p ≠ 45979404571 :=
    ⟨ha, hlo, hhi, hn.1, hn.2⟩
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 13 + (a : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, heq, Nat.add_sub_cancel, if_pos hband] using hc
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp

set_option maxHeartbeats 2500000 in
/-- The refined cutoff for all simple primes outside the indicated core. -/
theorem additional_prime_bound_with_5502883387_and_1420485343 {m e x : ℕ} {P : Finset ℕ}
    (b c : Bool) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith5502883387And1420485343 b c ⊆ P)
    (h281 : b = false → 28194111487 ∉ P) (h459 : c = false → 45979404571 ∉ P)
    (hx : x ∈ P) (hxOut : x ∉ coreWith5502883387And1420485343 b c) :
    cutoffWith5502883387And1420485343 b c ≤ x := by
  classical
  by_contra! hsmall
  let S := coreWith5502883387And1420485343 b c
  let R := P.filter (fun q => q ∉ S)
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx, hxOut⟩
  let p := R.min' ⟨x, hxR⟩
  obtain ⟨hp, hOut⟩ := Finset.mem_filter.mp (Finset.min'_mem R ⟨x, hxR⟩)
  have hmin (r : ℕ) (hr : r ∈ P) (hout : r ∉ S) : p ≤ r :=
    Finset.min'_le R r (Finset.mem_filter.mpr ⟨hr, hout⟩)
  change p ∈ P at hp
  change p ∉ S at hOut
  have hpSmall := (hmin x hx hxOut).trans_lt hsmall
  have hpLow := exact_lower_cutoff b c hP E hCore hp hOut
  have hpLarge : 3 ≤ p := (by cases b <;> cases c <;> decide : 3 ≤ lowerCutoff b c).trans hpLow
  have hpBound : p < 1000000000000 :=
    hpSmall.trans_le (by cases b <;> cases c <;> decide)
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2
    (by decide : ¬ 2 ∣ (1 : ℕ)) (one_dvd (p + 1))
  have htSmall : t < p := by clear * - ht hpLarge; omega
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hmin
    (fun r hr _ => classify_core b c r hr) hp hOut ht htpos htSmall
  have hDpos : 0 < ∏ r ∈ D, r := by
    apply Finset.prod_pos
    intro r hr
    have h := hD hr
    cases b <;> cases c <;>
      simp [unassignedWith5502883387And1420485343, Finset.mem_insert, Finset.mem_singleton] at h <;>
      omega
  have hDlo := Nat.le_mul_of_pos_left (∏ r ∈ D, r) (by positivity : 0 < 2 ^ i * 41 ^ j)
  have hDhi : ∏ r ∈ D, r ≤ 500000000000 := by clear * - ht hpBound hDlo hform; omega
  obtain ⟨a, ha, haMem⟩ := cofactors_complete b c D (Finset.mem_powerset.mpr hD) hDhi
  have hPow : 2 ^ i * 41 ^ j ≤ t := hform.symm ▸ Nat.le_mul_of_pos_right _ hDpos
  have hT : 2 ^ i * 41 ^ j < 1000000000000 := by clear * - hPow ht hpBound; omega
  have hi : i < 39 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hle := Nat.le_mul_of_pos_right (2 ^ i) (by positivity : 0 < 41 ^ j)
    norm_num at hpow
    clear * - hpow hle hPow ht hpBound
    omega
  have hj : j < 8 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 41) h
    have hle := Nat.le_mul_of_pos_left (41 ^ j) (by positivity : 0 < 2 ^ i)
    norm_num at hpow
    clear * - hpow hle hT
    omega
  have heq : 2 ^ (i + 1) * 41 ^ j * cofactorChoice a = p + 1 := by
    rw [ha, pow_succ]
    calc 2 ^ i * 2 * 41 ^ j * ∏ r ∈ D, r = 2 * (2 ^ i * 41 ^ j * ∏ r ∈ D, r) := by ring
      _ = p + 1 := by rw [← hform]; simpa only [mul_one] using ht.symm
  let ifin : Fin 40 := ⟨i + 1, by omega⟩
  have hipos : 0 < (ifin : ℕ) := Nat.succ_pos i
  rcases checked_prime b c ifin ⟨j, hj⟩ a hipos heq haMem hpLow hpSmall
      (hP p hp).1 with he | he
  · have hmem : 28194111487 ∈ P := he ▸ hp
    have hnotmem : 28194111487 ∉ S := he ▸ hOut
    cases b
    · exact h281 rfl hmem
    · exact hnotmem (by cases c <;> decide)
  · have hmem : 45979404571 ∈ P := he ▸ hp
    have hnotmem : 45979404571 ∉ S := he ▸ hOut
    cases c
    · exact h459 rfl hmem
    · exact hnotmem (by cases b <;> decide)

end OMA.Erdos1052Z41With26407
