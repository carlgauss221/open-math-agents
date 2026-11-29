import Erdos1052Z11UniqueSourcesAtCore33
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SupportedSieveAfterCore36

open scoped BigOperators
open OMA.Erdos1052Z11UniqueSourcesAtCore33 (coreWithSmall1289301463Source)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private five_dvd_seed from Erdos1052Z11SieveAfter10307263
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- Candidate primes for the first exterior simple prime in this interval. -/
def closePrimes : Finset ℕ := {1965081755647, 2078764168447, 2414538435583, 2697800418367}

private def freeList : List ℕ :=
  [228223, 493567, 738197503, 907039141, 959512447, 2147477503, 2147483647,
    2618044087, 3429742051, 3832102867, 16240345087, 27437936767, 165030587263]

private def free : Finset ℕ := freeList.toFinset

private def multiplierList : List ℕ := 1 :: 112643341441 :: freeList

private def multipliers : Finset ℕ := multiplierList.toFinset

private theorem core_cover : ∀ c ∈ coreWithSmall1289301463Source,
    c = 5 ∨ c = 61 ∨ c ∈ free ∨ ∃ q ∈ coreWithSmall1289301463Source, c ∣ q + 1 := by
  decide +kernel

private theorem pair_product_le {T : Finset ℕ} {c d : ℕ}
    (hPos : 0 < ∏ x ∈ T, x) (hc : c ∈ T) (hd : d ∈ T) (hne : c ≠ d)
    (hBound : 2 * (∏ x ∈ T, x) ≤ 3930163511293) : 2 * c * d ≤ 3930163511293 := by
  have hsub : ({c, d} : Finset ℕ) ⊆ T := Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)
  have hne' : c ∉ ({d} : Finset ℕ) := by simpa using hne
  have hprod : c * d ∣ ∏ x ∈ T, x := by
    simpa only [Finset.prod_insert hne', Finset.prod_singleton] using
      (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hsub)
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hPos hprod)).trans hBound

private theorem checked_pairs : ∀ c ∈ free, ∀ d ∈ free,
    c ≠ d → 2 * c * d ≤ 3930163511293 →
    (c = 228223 ∧ d = 493567) ∨ (c = 493567 ∧ d = 228223) := by
  decide +kernel

private theorem multipliers_cover {T : Finset ℕ} (hT : T ⊆ free)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 3930163511293) : (∏ c ∈ T, c) ∈ multipliers := by
  by_cases hEmpty : T = ∅
  · subst T
    simpa only [Finset.prod_empty] using (by decide : 1 ∈ multipliers)
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  by_cases hUnique : ∀ d ∈ T, d = c
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, hUnique⟩, Finset.prod_singleton]
    have hmem := List.mem_toFinset.mp (hT hc)
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
  push Not at hUnique
  obtain ⟨d, hd, hne⟩ := hUnique
  have hPositive : ∀ x ∈ free, 0 < x := by decide
  have hPos : 0 < ∏ x ∈ T, x := Finset.prod_pos fun x hx => hPositive x (hT hx)
  have hPair := checked_pairs c (hT hc) d (hT hd) hne.symm (pair_product_le hPos hc hd hne.symm hBound)
  have hPairIn : ({228223, 493567} : Finset ℕ) ⊆ T := by
    rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)
    · exact Finset.insert_subset hd (Finset.singleton_subset_iff.mpr hc)
  have hSub : T ⊆ ({228223, 493567} : Finset ℕ) := by
    intro x hx
    by_contra hxOut
    have hx228 : x ≠ 228223 := fun h => hxOut (Finset.mem_insert.mpr (Or.inl h))
    have h228 := hPairIn (by decide : (228223 : ℕ) ∈ ({228223, 493567} : Finset ℕ))
    have hcases := checked_pairs x (hT hx) 228223 (by decide) hx228
      (pair_product_le hPos hx h228 hx228 hBound)
    rcases hcases with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hx228 heq
    · exact hxOut (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr heq))
  rw [Finset.Subset.antisymm hSub hPairIn]
  decide +kernel

/-- When the other prime factors of the successor lie in the core, its odd
part away from 11 is a squarefree product of the unused factors. -/
private theorem successor_shape {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : coreWithSmall1289301463Source ⊆ P) (hp : p ∈ P) (hpOut : p ∉ coreWithSmall1289301463Source)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreWithSmall1289301463Source) :
    ∃ a b : ℕ, 0 < a ∧ ∃ T ⊆ free,
      p + 1 = 2 ^ a * 11 ^ b * ∏ c ∈ T, c := by
  classical
  obtain ⟨_, _, F3, F4, _, F6, _, F8⟩ := facts hP (supported_eleven (e := e)) E
  have hAllowed (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ free := by
    have hc11' : c ∉ ({11} : Finset ℕ) := by simpa using hc11
    have hcC := hFactors c hc hc2 hc11 hcd
    rcases core_cover c hcC with rfl | rfl | hcFree | ⟨q, hq, hqd⟩
    · exact (F4 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) p hp hcd).elim
    · exact (F8 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hcd).elim
    · exact hcFree
    · have hpEq := F3 c hc hc2 hc11' p hp q (hC hq) hcd hqd
      exact (hpOut (hpEq ▸ hq)).elim
  let S := insert 2 (insert 11 free)
  have hSupp : (p + 1).primeFactors ⊆ S := by
    intro c hc
    obtain ⟨hcPrime, hcd, _⟩ := Nat.mem_primeFactors.mp hc
    by_cases htwo : c = 2
    · exact Finset.mem_insert.mpr (Or.inl htwo)
    by_cases heleven : c = 11
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl heleven)))
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAllowed c hcPrime htwo heleven hcd))
  have hAvailable : free ⊆ coreWithSmall1289301463Source := by decide
  let T := free.filter (fun c => c ∣ p + 1)
  have hpow : (∏ c ∈ free, c ^ (p + 1).factorization c) = ∏ c ∈ T, c := by
    rw [show T = free.filter (fun c => c ∣ p + 1) by rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro c hc
    split_ifs with hd
    · have hcp := (hP c (hC (hAvailable hc))).1
      have hc2 := (hP c (hC (hAvailable hc))).2
      have hc11 : c ∉ ({11} : Finset ℕ) := by
        have hn : ∀ r ∈ free, r ∉ ({11} : Finset ℕ) := by decide
        exact hn c hc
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
      simp only [S, Finset.prod_insert (by decide : 2 ∉ insert 11 free),
        Finset.prod_insert (by decide : 11 ∉ free), hpow, mul_assoc]

private def witness : ℕ → ℕ
  | 1035085021183 => 31
  | 1039382085631 => 409007
  | 1099508481535 => 5
  | 1099511627263 => 7
  | 1141246682443 => 7
  | 1207269217747 => 23
  | 1244220674047 => 13
  | 1271831342671 => 1033
  | 1277111238655 => 5
  | 1320244698103 => 18169
  | 1340438572543 => 7
  | 1423241904127 => 47
  | 1429150367743 => 7
  | 1511824162111 => 29
  | 1511828486143 => 149
  | 1511828487487 => 23
  | 1710803426815 => 5
  | 1748768096173 => 7
  | 1756027930111 => 7
  | 1756027953151 => 89
  | 1843103037247 => 19
  | 1857616160767 => 61
  | 1914473283583 => 7
  | 1956957618175 => 5
  | 1962036667903 => 13
  | 1965081491455 => 5
  | 2078758222903 => 1361
  | 2078764170295 => 5
  | 2078764171135 => 5
  | 2199023255551 => 13367
  | 2352354711871 => 80911
  | 2414538403903 => 41
  | 2534266676215 => 5
  | 2554222221055 => 5
  | 2632400764927 => 569
  | 2690816724991 => 87013
  | 2701987050751 => 43
  | 2701987414015 => 5
  | 2858300731615 => 5
  | 2858300735311 => 7
  | 3023656976383 => 269
  | 3234487728823 => 13
  | 3319990305367 => 29
  | 3319990348927 => 7
  | 3512055553951 => 7
  | 3512055906175 => 5
  | 3604586926111 => 79
  | 3619551051775 => 5
  | 3699872996863 => 1451
  | 3709475575255 => 5
  | 3715232194783 => 36761
  | 3715232694271 => 7
  | 3930163505971 => 173
  | 3930163511053 => 13
  | _ => 3

private def cell (p : ℕ) : Bool :=
  if 946965165806 ≤ p ∧ p ≤ 3930163511292 ∧ p ∉ closePrimes then
    let d := witness p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 12).all fun b => multiplierList.all fun d => cell (2 ^ a * 11 ^ b * d - 1)
  else true

private theorem checked (a : Fin 42) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem interval_cases {p a b d : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hd : d ∈ multipliers)
    (hform : p + 1 = 2 ^ a * 11 ^ b * d)
    (hLo : 946965165806 ≤ p) (hHi : p ≤ 3930163511292) :
    p ∈ closePrimes := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hform)
  have hCap : p + 1 ≤ 3930163511293 := Nat.succ_le_succ hHi
  have ha42 : a < 42 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hform, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 42 ≤ 3930163511293)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hb12 : b < 12 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hB : 2 * 11 ^ b ≤ p + 1 :=
      (Nat.mul_le_mul_right (11 ^ b) hTwo).trans
        (hform ▸ Nat.le_mul_of_pos_right (2 ^ a * 11 ^ b) hdPos)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 12 ≤ 3930163511293)
      ((Nat.mul_le_mul_left 2 hPow).trans (hB.trans hCap))
  have hrow := checked ⟨a, ha42⟩
  change row a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow b (List.mem_range.mpr hb12)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  rw [← hform, Nat.add_sub_cancel] at hcell
  by_contra hbad
  have hcond : 946965165806 ≤ p ∧ p ≤ 3930163511292 ∧ p ∉ closePrimes :=
    ⟨hLo, hHi, hbad⟩
  have hD : 2 ≤ witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- The only exterior simple primes in this interval with successor factors
in the 36-prime core apart from 2 and 11. -/
theorem interval_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWithSmall1289301463Source ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ coreWithSmall1289301463Source)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreWithSmall1289301463Source)
    (hLo : 946965165806 ≤ p) (hHi : p ≤ 3930163511292) :
    p ∈ closePrimes := by
  obtain ⟨a, b, ha, T, hT, hEq⟩ := successor_shape hP E hm4 he4 hC hp hpOut hFactors
  let d := ∏ c ∈ T, c
  have hTwo : 2 ≤ 2 ^ a * 11 ^ b :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hD : d ∈ multipliers :=
    multipliers_cover hT ((Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_succ hHi))
  exact interval_cases (hP p hp).1 ha hD hEq hLo hHi

end OMA.Erdos1052Z11SupportedSieveAfterCore36
