import Erdos1052Z11UniqueSourcesAtCore33
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SupportedSieveAfterCore38

open scoped BigOperators
open OMA.Erdos1052Z11UniqueSourcesAtCore33 (coreWithSmall1289301463Source)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private five_dvd_seed from Erdos1052Z11SieveAfter10307263
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- The 36-prime core enlarged by its first pair of exterior primes. -/
def coreWithFirstPair : Finset ℕ :=
  insert 1965081755647 (insert 2078764168447 coreWithSmall1289301463Source)

/-- Candidate primes for the first exterior simple prime in this interval. -/
def closePrimes : Finset ℕ := {16630113370111, 18259946919103, 20402115663907, 28096443473053, 29045383358287}

private def freeList : List ℕ :=
  [228223, 493567, 907039141, 959512447, 2147477503, 2147483647, 2618044087,
    3429742051, 3832102867, 16240345087, 27437936767, 165030587263, 1965081755647, 2078764168447]

private def free : Finset ℕ := freeList.toFinset

private def multiplierList : List ℕ := 1 :: 112643341441 :: freeList

private def multipliers : Finset ℕ := multiplierList.toFinset

private theorem core_cover : ∀ c ∈ coreWithFirstPair,
    c = 5 ∨ c = 61 ∨ c ∈ free ∨ ∃ q ∈ coreWithFirstPair, c ∣ q + 1 := by
  decide +kernel

private theorem pair_product_le {T : Finset ℕ} {c d U : ℕ}
    (hPos : 0 < ∏ x ∈ T, x) (hc : c ∈ T) (hd : d ∈ T) (hne : c ≠ d)
    (hBound : 2 * (∏ x ∈ T, x) ≤ U) : 2 * c * d ≤ U := by
  have hsub : ({c, d} : Finset ℕ) ⊆ T := Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)
  have hne' : c ∉ ({d} : Finset ℕ) := by simpa using hne
  have hprod : c * d ∣ ∏ x ∈ T, x := by
    simpa only [Finset.prod_insert hne', Finset.prod_singleton] using
      (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hsub)
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hPos hprod)).trans hBound

/-- If only one unordered pair of free factors fits the bound, the product of any
fitting subset is 1, a single free factor, or the product of that pair. -/
theorem multipliers_cover_for_core {F T : Finset ℕ} {u v U : ℕ} (hT : T ⊆ F)
    (hBound : 2 * (∏ c ∈ T, c) ≤ U) (huv : u ≠ v)
    (hPositive : ∀ x ∈ F, 0 < x)
    (hPairs : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → 2 * c * d ≤ U →
      (c = u ∧ d = v) ∨ (c = v ∧ d = u)) :
    (∏ c ∈ T, c) ∈ insert 1 (insert (u * v) F) := by
  by_cases hEmpty : T = ∅
  · subst T
    rw [Finset.prod_empty]
    exact Finset.mem_insert_self _ _
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  by_cases hUnique : ∀ d ∈ T, d = c
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, hUnique⟩, Finset.prod_singleton]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hT hc))
  push Not at hUnique
  obtain ⟨d, hd, hne⟩ := hUnique
  have hPos : 0 < ∏ x ∈ T, x := Finset.prod_pos fun x hx => hPositive x (hT hx)
  have hPair := hPairs c (hT hc) d (hT hd) hne.symm (pair_product_le hPos hc hd hne.symm hBound)
  have hPairIn : ({u, v} : Finset ℕ) ⊆ T := by
    rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)
    · exact Finset.insert_subset hd (Finset.singleton_subset_iff.mpr hc)
  have hSub : T ⊆ ({u, v} : Finset ℕ) := by
    intro x hx
    by_contra hxOut
    have hxu : x ≠ u := fun h => hxOut (Finset.mem_insert.mpr (Or.inl h))
    have hu := hPairIn (Finset.mem_insert_self u {v})
    have hcases := hPairs x (hT hx) u (hT hu) hxu (pair_product_le hPos hx hu hxu hBound)
    rcases hcases with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hxu heq
    · exact hxOut (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr heq))
  have huv' : u ∉ ({v} : Finset ℕ) := by simpa using huv
  rw [Finset.Subset.antisymm hSub hPairIn, Finset.prod_insert huv', Finset.prod_singleton]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

private theorem checked_pairs : ∀ c ∈ free, ∀ d ∈ free,
    c ≠ d → 2 * c * d ≤ 30273067504291 →
    (c = 228223 ∧ d = 493567) ∨ (c = 493567 ∧ d = 228223) := by
  decide +kernel

private theorem multipliers_cover {T : Finset ℕ} (hT : T ⊆ free)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 30273067504291) : (∏ c ∈ T, c) ∈ multipliers := by
  have hEq : insert 1 (insert (228223 * 493567) free) = multipliers := by decide +kernel
  rw [← hEq]
  exact multipliers_cover_for_core hT hBound (by decide) (by decide) checked_pairs

/-- When the other prime factors of the successor lie in the core, its odd
part away from 11 is a squarefree product of the unused factors. -/
theorem successor_shape_for_core {m e p : ℕ} {P C F : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hCore : C ⊆ P) (hFree : F ⊆ C) (hf11 : 11 ∉ F)
    (hCover : ∀ c ∈ C, c = 5 ∨ c = 61 ∨ c ∈ F ∨ ∃ q ∈ C, c ∣ q + 1)
    (hp : p ∈ P) (hpOut : p ∉ C)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ C) :
    ∃ a b : ℕ, 0 < a ∧ ∃ T ⊆ F,
      p + 1 = 2 ^ a * 11 ^ b * ∏ c ∈ T, c := by
  classical
  obtain ⟨_, _, F3, F4, _, F6, _, F8⟩ := facts hP (supported_eleven (e := e)) E
  have hAllowed (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ F := by
    have hc11' : c ∉ ({11} : Finset ℕ) := by simpa using hc11
    have hcC := hFactors c hc hc2 hc11 hcd
    rcases hCover c hcC with rfl | rfl | hcFree | ⟨q, hq, hqd⟩
    · exact (F4 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) p hp hcd).elim
    · exact (F8 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hcd).elim
    · exact hcFree
    · have hpEq := F3 c hc hc2 hc11' p hp q (hCore hq) hcd hqd
      exact (hpOut (hpEq ▸ hq)).elim
  have hTwoOutside : 2 ∉ insert 11 F := by
    intro h
    have hf := (Finset.mem_insert.mp h).resolve_left (by decide : (2 : ℕ) ≠ 11)
    exact (hP 2 (hCore (hFree hf))).2 rfl
  let S := insert 2 (insert 11 F)
  have hSupp : (p + 1).primeFactors ⊆ S := by
    intro c hc
    obtain ⟨hcPrime, hcd, _⟩ := Nat.mem_primeFactors.mp hc
    by_cases htwo : c = 2
    · exact Finset.mem_insert.mpr (Or.inl htwo)
    by_cases heleven : c = 11
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl heleven)))
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAllowed c hcPrime htwo heleven hcd))
  let T := F.filter (fun c => c ∣ p + 1)
  have hpow : (∏ c ∈ F, c ^ (p + 1).factorization c) = ∏ c ∈ T, c := by
    rw [show T = F.filter (fun c => c ∣ p + 1) by rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro c hc
    split_ifs with hd
    · have hcp := (hP c (hCore (hFree hc))).1
      have hc2 := (hP c (hCore (hFree hc))).2
      have hc11 : c ∉ ({11} : Finset ℕ) := fun h =>
        hf11 ((Finset.mem_singleton.mp h) ▸ hc)
      have hlo := (hcp.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hd
      have hhi : (p + 1).factorization c < 2 := by
        by_contra! h
        have hdvd := (hcp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h
        exact F6 c hcp hc2 hc11 p hp (by simpa only [pow_two] using hdvd)
      have heq := Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
      rw [heq, pow_one]
    · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
  have hE : p + 1 = ∏ c ∈ S, c ^ (p + 1).factorization c := by
    calc
      p + 1 = ∏ c ∈ (p + 1).primeFactors, c ^ (p + 1).factorization c :=
        (Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero p)).symm
      _ = ∏ c ∈ S, c ^ (p + 1).factorization c := by
        apply Finset.prod_subset hSupp
        intro c _ hcNot
        have hzero := Finsupp.notMem_support_iff.mp
          (show c ∉ (p + 1).factorization.support by simpa only [Nat.support_factorization] using hcNot)
        rw [hzero, pow_zero]
  have hTwo : 2 ∣ p + 1 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have ha : 0 < (p + 1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hTwo
  refine ⟨(p + 1).factorization 2, (p + 1).factorization 11, ha, T, Finset.filter_subset _ _, ?_⟩
  calc
    p + 1 = ∏ c ∈ S, c ^ (p + 1).factorization c := hE
    _ = 2 ^ (p + 1).factorization 2 * 11 ^ (p + 1).factorization 11 * ∏ c ∈ T, c := by
      simp only [S, Finset.prod_insert hTwoOutside,
        Finset.prod_insert hf11, hpow, mul_assoc]

/-- When the other prime factors of the successor lie in the core, its odd
part away from 11 is a squarefree product of the unused factors. -/
private theorem successor_shape {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hCore : coreWithFirstPair ⊆ P) (hp : p ∈ P) (hpOut : p ∉ coreWithFirstPair)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreWithFirstPair) :
    ∃ a b : ℕ, 0 < a ∧ ∃ T ⊆ free,
      p + 1 = 2 ^ a * 11 ^ b * ∏ c ∈ T, c := by
  exact successor_shape_for_core hP E hm4 he4 hCore (by decide) (by decide) core_cover hp hpOut hFactors

private def witness : ℕ → ℕ
  | 15720654044215 => 5
  | 15720654045175 => 5
  | 16561360338943 => 7
  | 16630113347575 => 5
  | 17592135704575 => 5
  | 17592186036223 => 17
  | 17789682508531 => 107
  | 18259946679523 => 61291
  | 19316305546735 => 5
  | 19316307483967 => 13
  | 19825228093615 => 5
  | 19907530784767 => 23
  | 20349301482751 => 67
  | 20433777071311 => 23
  | 20433779818495 => 5
  | 21123915169663 => 15647
  | 21447017160703 => 3088171
  | 22771870466047 => 19
  | 22866405883903 => 43
  | 24189186593791 => 271
  | 24189255799807 => 7
  | 25107427013767 => 7
  | 26559920126761 => 7
  | 26559922790455 => 5
  | 27259688628721 => 1146179
  | 27372854829055 => 5
  | 27980289538783 => 34361
  | 28096446881791 => 43
  | 28096447250431 => 7
  | 29489648595967 => 7
  | 29721858572287 => 7
  | _ => 3

private def cell (p : ℕ) : Bool :=
  if 15136533752146 ≤ p ∧ p ≤ 30273067504290 ∧ p ∉ closePrimes then
    let d := witness p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 13).all fun b => multiplierList.all fun d => cell (2 ^ a * 11 ^ b * d - 1)
  else true

private theorem checked (a : Fin 45) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem interval_cases {p a b d : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hd : d ∈ multipliers)
    (hform : p + 1 = 2 ^ a * 11 ^ b * d)
    (hLo : 15136533752146 ≤ p) (hHi : p ≤ 30273067504290) :
    p ∈ closePrimes := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hform)
  have hCap : p + 1 ≤ 30273067504291 := Nat.succ_le_succ hHi
  have ha45 : a < 45 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hform, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 45 ≤ 30273067504291)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hb13 : b < 13 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hB : 2 * 11 ^ b ≤ p + 1 :=
      (Nat.mul_le_mul_right (11 ^ b) hTwo).trans
        (hform ▸ Nat.le_mul_of_pos_right (2 ^ a * 11 ^ b) hdPos)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 13 ≤ 30273067504291)
      ((Nat.mul_le_mul_left 2 hPow).trans (hB.trans hCap))
  have hrow := checked ⟨a, ha45⟩
  change row a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow b (List.mem_range.mpr hb13)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  rw [← hform, Nat.add_sub_cancel] at hcell
  by_contra hbad
  have hcond : 15136533752146 ≤ p ∧ p ≤ 30273067504290 ∧ p ∉ closePrimes :=
    ⟨hLo, hHi, hbad⟩
  have hD : 2 ≤ witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- The only exterior simple primes in this interval with successor factors
in the 38-prime core apart from 2 and 11. -/
theorem interval_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWithFirstPair ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ coreWithFirstPair)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreWithFirstPair)
    (hLo : 15136533752146 ≤ p) (hHi : p ≤ 30273067504290) :
    p ∈ closePrimes := by
  obtain ⟨a, b, ha, T, hT, hEq⟩ := successor_shape hP E hm4 he4 hCore hp hpOut hFactors
  let d := ∏ c ∈ T, c
  have hTwo : 2 ≤ 2 ^ a * 11 ^ b :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hD : d ∈ multipliers :=
    multipliers_cover hT ((Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_succ hHi))
  exact interval_cases (hP p hp).1 ha hD hEq hLo hHi

end OMA.Erdos1052Z11SupportedSieveAfterCore38
