import Erdos1052H2Z41ExcludeBothDeepSources

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private even_supplier_multiplier from Erdos1052H2Z41LeafSources

/-- The presence of the shared source of 33554167 and 26407. -/
def sharedSourceCore : Finset ℕ := insert 1772129775937 coreWith33554167

/-- The small-prime configurations considered in the shared-source core. -/
inductive SharedSourceCase where
  | base
  | with7414796863
  | with1762131967
  | with1762131967And7414796863
  | with1762131967And2751458011
  deriving DecidableEq

def coreWithSharedSource (b : SharedSourceCase) : Finset ℕ :=
  match b with
  | .base => sharedSourceCore
  | .with7414796863 => insert 7414796863 sharedSourceCore
  | .with1762131967 => insert 1762131967 sharedSourceCore
  | .with1762131967And7414796863 => insert 1762131967 (insert 7414796863 sharedSourceCore)
  | .with1762131967And2751458011 => insert 1762131967 (insert 2751458011 sharedSourceCore)

def unassignedWithSharedSource (b : SharedSourceCase) : Finset ℕ :=
  let common := ({166783, 2096893, 1772129775937} : Finset ℕ)
  match b with
  | .base => insert 3361 (insert 16777183 common)
  | .with7414796863 => insert 7414796863 (insert 3361 (insert 16777183 common))
  | .with1762131967 => insert 1762131967 (insert 16777183 common)
  | .with1762131967And7414796863 => insert 1762131967 (insert 7414796863 (insert 16777183 common))
  | .with1762131967And2751458011 => insert 1762131967 (insert 2751458011 common)

def smallPrimesWithSharedSource : Finset ℕ := {1762131967, 2147483647, 2751458011, 7414796863}

private def lowerCutoff (b : SharedSourceCase) : ℕ :=
  match b with
  | .base => 1057839254
  | .with7414796863 => 1233870613
  | .with1762131967 => 2646701193
  | .with1762131967And7414796863 => 4115846883
  | .with1762131967And2751458011 => 69516116467

def sharedSourceCutoff (b : SharedSourceCase) : ℕ :=
  match b with
  | .base | .with7414796863 => 14825182783
  | .with1762131967 | .with1762131967And7414796863 => 45979404571
  | .with1762131967And2751458011 => 448141918207

/-- For either of the two supplied primes, no other simple source can coexist
with 1772129775937. -/
theorem shared_source_is_unique {m e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : sharedSourceCore ⊆ P) (hp : p ∈ P)
    (hq : q = 26407 ∨ q = 33554167) (hd : q ∣ p + 1) : p = 1772129775937 := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  rcases hq with rfl | rfl
  · exact F3 26407 (hP _ (hCore (by decide))).1 (by decide) (by decide) p hp
      1772129775937 (hCore (by decide)) hd (by decide)
  · exact F3 33554167 (hP _ (hCore (by decide))).1 (by decide) (by decide) p hp
      1772129775937 (hCore (by decide)) hd (by decide)

private theorem exact_lower_cutoff {m e p : ℕ} {P : Finset ℕ} (b : SharedSourceCase)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : coreWithSharedSource b ⊆ P) (hp : p ∈ P)
    (hout : p ∉ coreWithSharedSource b) : lowerCutoff b ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / ((lowerCutoff b - 1 : ℕ) : ℚ)) *
      ∏ q ∈ coreWithSharedSource b, (1 + 1 / (q : ℚ)) := by
    cases b <;> norm_num [lowerCutoff, coreWithSharedSource, sharedSourceCore,
      coreWith33554167, coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  have hpos : 1 ≤ lowerCutoff b := by cases b <;> decide
  have hlt := OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hCore hcap p hp hout
  omega

private theorem classify_core (b : SharedSourceCase) : ∀ r ∈ coreWithSharedSource b,
    r ∈ unassignedWithSharedSource b ∨ r = 5 ∨ ∃ u ∈ coreWithSharedSource b, r ∣ u + 1 := by
  cases b <;> decide

private def cofactors (b : SharedSourceCase) : Finset ℕ :=
  match b with
  | .base => {1, 3361, 166783, 2096893, 16777183, 560557663, 7047657373, 56388112063}
  | .with7414796863 => {1, 3361, 166783, 2096893, 16777183, 560557663, 7047657373, 7414796863, 56388112063}
  | .with1762131967 => {1, 166783, 2096893, 16777183, 1762131967}
  | .with1762131967And7414796863 => {1, 166783, 2096893, 16777183, 1762131967, 7414796863}
  | .with1762131967And2751458011 => {1, 166783, 2096893, 1762131967, 2751458011}

private def cofactorChoice : Fin 11 → ℕ := ![1, 3361, 166783, 2096893, 16777183, 560557663, 1762131967, 2751458011, 7047657373, 7414796863, 56388112063]

set_option maxRecDepth 16384 in
private theorem cofactors_complete (b : SharedSourceCase) :
    ∀ D ∈ (unassignedWithSharedSource b).powerset,
    ∏ r ∈ D, r ≤ 224070959104 →
      ∃ a : Fin 11, cofactorChoice a = ∏ r ∈ D, r ∧ cofactorChoice a ∈ cofactors b := by
  cases b <;> decide

private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 1 => #[0, 0, 0, 0, 0, 5, 47, 0, 5, 5, 0, 0, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 2 => #[0, 0, 0, 0, 0, 3, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 3 => #[0, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 4 => #[0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 103, 7, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 5 => #[0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19559]
  | 6 => #[0, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 13, 31, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 7 => #[0, 0, 0, 0, 17, 0, 5, 37309, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29201, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 8 => #[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 59, 73, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 9 => #[0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 10 => #[0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 227, 11, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163]
  | 11 => #[0, 0, 0, 21407, 33773, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2593, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 12 => #[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 431, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 13 => #[0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1289]
  | 14 => #[0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 59, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3557]
  | 15 => #[0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 16 => #[0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 17 => #[0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 337]
  | 18 => #[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43]
  | 19 => #[0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 20 => #[0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 21 => #[0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 22 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31]
  | 23 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 199]
  | 24 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 25 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 26 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 223, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 27 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 28 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 29 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 30 => #[3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 107687]
  | 31 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 32 => #[3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 33 => #[7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 34 => #[3]
  | 35 => #[31]
  | 37 => #[223]
  | 38 => #[3]
  | _ => #[]

private def checkedCell (b : SharedSourceCase) (i : Fin 39) (j : Fin 8) (r : Fin 11) : Bool :=
  let p := 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactorChoice r - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 11 + (r : ℕ)) 0
  if cofactorChoice r ∈ cofactors b ∧ lowerCutoff b ≤ p ∧ p < sharedSourceCutoff b ∧
      p ∉ smallPrimesWithSharedSource then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (b : SharedSourceCase) (i : Fin 39) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 8).all (fun j => (List.finRange 11).all (fun r => checkedCell b i j r))
  else true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem checked_rows (b : SharedSourceCase) (i : Fin 39) : checkedRow b i = true := by
  cases b <;> fin_cases i <;> rfl

private theorem checked_prime (b : SharedSourceCase) (i : Fin 39) (j : Fin 8) (r : Fin 11)
    (hi : 0 < (i : ℕ)) {p : ℕ} (heq : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactorChoice r = p + 1)
    (hco : cofactorChoice r ∈ cofactors b) (hlo : lowerCutoff b ≤ p)
    (hhi : p < sharedSourceCutoff b) (hp : p.Prime) : p ∈ smallPrimesWithSharedSource := by
  by_contra hnot
  have ht := checked_rows b i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hc := ht j (by simp) r (by simp)
  have hband : cofactorChoice r ∈ cofactors b ∧ lowerCutoff b ≤ p ∧ p < sharedSourceCutoff b ∧
      p ∉ smallPrimesWithSharedSource := ⟨hco, hlo, hhi, hnot⟩
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 11 + (r : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, heq, Nat.add_sub_cancel, if_pos hband] using hc
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp

set_option maxHeartbeats 2600000 in
/-- Once the designated small primes have been included, the least-prime
sieve raises the lower bound for every other simple prime. -/
theorem additional_prime_bound_with_shared_source {m e x : ℕ} {P : Finset ℕ}
    (b : SharedSourceCase) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWithSharedSource b ⊆ P)
    (hSmall : ∀ q ∈ smallPrimesWithSharedSource, q ∈ P → q ∈ coreWithSharedSource b)
    (hx : x ∈ P) (hxOut : x ∉ coreWithSharedSource b) : sharedSourceCutoff b ≤ x := by
  classical
  by_contra! hsmall
  let S := coreWithSharedSource b
  let R := P.filter (fun q => q ∉ S)
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx, hxOut⟩
  let p := R.min' ⟨x, hxR⟩
  obtain ⟨hp, hOut⟩ := Finset.mem_filter.mp (Finset.min'_mem R ⟨x, hxR⟩)
  have hmin (r : ℕ) (hr : r ∈ P) (hout : r ∉ S) : p ≤ r :=
    Finset.min'_le R r (Finset.mem_filter.mpr ⟨hr, hout⟩)
  change p ∈ P at hp
  change p ∉ S at hOut
  have hpSmall := (hmin x hx hxOut).trans_lt hsmall
  have hpLow := exact_lower_cutoff b hP E hCore hp hOut
  have hpLarge : 3 ≤ p := (by cases b <;> decide : 3 ≤ lowerCutoff b).trans hpLow
  have hpBound : p < 448141918207 := hpSmall.trans_le (by cases b <;> decide)
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2
    (by decide : ¬ 2 ∣ (1 : ℕ)) (one_dvd (p + 1))
  have htSmall : t < p := by clear * - ht hpLarge; omega
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hmin
    (fun r hr _ => classify_core b r hr) hp hOut ht htpos htSmall
  have hDpos : 0 < ∏ r ∈ D, r := by
    apply Finset.prod_pos
    intro r hr
    have h := hD hr
    cases b <;>
      simp [unassignedWithSharedSource, Finset.mem_insert, Finset.mem_singleton] at h <;>
      omega
  have hDlo := Nat.le_mul_of_pos_left (∏ r ∈ D, r) (by positivity : 0 < 2 ^ i * 41 ^ j)
  have hDhi : ∏ r ∈ D, r ≤ 224070959104 := by clear * - ht hpBound hDlo hform; omega
  obtain ⟨a, ha, haMem⟩ := cofactors_complete b D (Finset.mem_powerset.mpr hD) hDhi
  have hPow : 2 ^ i * 41 ^ j ≤ t := hform.symm ▸ Nat.le_mul_of_pos_right _ hDpos
  have hi : i < 38 := by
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
    clear * - hpow hle hPow ht hpBound
    omega
  have heq : 2 ^ (i + 1) * 41 ^ j * cofactorChoice a = p + 1 := by
    rw [ha, pow_succ]
    calc 2 ^ i * 2 * 41 ^ j * ∏ r ∈ D, r = 2 * (2 ^ i * 41 ^ j * ∏ r ∈ D, r) := by ring
      _ = p + 1 := by rw [← hform]; simpa only [mul_one] using ht.symm
  let iFin : Fin 39 := ⟨i + 1, by omega⟩
  have hPrimeCase := checked_prime b iFin ⟨j, hj⟩ a (Nat.succ_pos i) heq haMem hpLow hpSmall (hP p hp).1
  exact hOut (hSmall p hPrimeCase hp)

end OMA.Erdos1052Z41With26407
