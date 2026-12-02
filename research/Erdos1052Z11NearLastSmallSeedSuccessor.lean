import Erdos1052Z11NearMinimumSupport
import Erdos1052Z11SupportedSieveAfterCore38
import Erdos1052Z11ExteriorBinaryBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearLastSmallSeedSuccessor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source

set_option maxRecDepth 13000
set_option maxHeartbeats 6000000

/-- Factors still available after accounting for successors inside the core and prefix. -/
def nearLastSmallAvailableFactors (b c : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (availableFactors b c ∪ U.erase c).filter
    (fun p => ∀ d ∈ coreWith2179742219647188991 b ∪ U, ¬ p ∣ d + 1)

private theorem near_last_small_successor_of_factors {n b c q : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    U ⊆ T → c ∈ U → q ∈ T \ U →
    (∀ a : ℕ, a.Prime → a ≠ 2 → a ≠ 11 → a ∣ q + 1 → a ∈ C ∪ U) →
    q ≤ 10 ^ 45 →
      ∃ a j : ℕ, 0 < a ∧ ∃ F ⊆ nearLastSmallAvailableFactors b c U,
        (F ∩ U.erase c).card ≤ 2 ∧
        2 ^ a * 11 ^ j * (25364273089539473407 : ℕ) ^ (F ∩ U.erase c).card ≤ q + 1 ∧
        q + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d := by
  intro P C T hUT hcU hqT hFactors hqHi
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  let D := insert c C
  let S := availableFactors b c
  let V := U.erase c
  let A := nearLastSmallAvailableFactors b c U
  have hUP : U ⊆ P := hUT.trans Finset.sdiff_subset
  have hD : D ⊆ P := Finset.insert_subset (hUP hcU) hCP
  have hJoin : D ∪ V = C ∪ U := by
    ext a
    simp only [D, V, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | hC) | ⟨_, hU⟩)
      · exact Or.inr hcU
      · exact Or.inl hC
      · exact Or.inr hU
    · rintro (ha | ha)
      · exact Or.inl (Or.inr ha)
      · by_cases heq : a = c
        · exact Or.inl (Or.inl heq)
        · exact Or.inr ⟨heq, ha⟩
  have hSet : P \ (D ∪ V) = T \ U := by
    rw [hJoin]
    ext a
    simp [T, Finset.mem_sdiff, not_or, and_assoc]
  have hLast : q ∈ P \ (D ∪ V) := hSet.symm ▸ hqT
  obtain ⟨_, hSD, hSNo, hDCover, _⟩ := available_factors_data hb hc
  change S ⊆ D at hSD
  have hDV : D ∪ V ⊆ P := Finset.union_subset hD ((Finset.erase_subset _ _).trans hUP)
  have hAvailable : A ⊆ S ∪ V := Finset.filter_subset _ _
  have hFree : A ⊆ D ∪ V :=
    hAvailable.trans (Finset.union_subset_union hSD (by intro p hp; exact hp))
  have hNo11 : 11 ∉ A := by
    intro hIn
    rcases Finset.mem_union.mp (hAvailable hIn) with hInS | hInV
    · exact hSNo hInS
    · have hEleven := hUP (Finset.mem_of_mem_erase hInV)
      simp [P] at hEleven
  have hAvailableOrSupplied (a : ℕ) (ha : a ∈ S ∪ V) :
      a ∈ A ∨ ∃ d ∈ D ∪ V, a ∣ d + 1 := by
    by_cases hUnused : ∀ d ∈ C ∪ U, ¬ a ∣ d + 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨ha, hUnused⟩)
    · push Not at hUnused
      obtain ⟨d, hd, hDiv⟩ := hUnused
      exact Or.inr ⟨d, hJoin.symm ▸ hd, hDiv⟩
  have hCover (a : ℕ) (ha : a ∈ D ∪ V) :
      a = 5 ∨ a = 61 ∨ a ∈ A ∨ ∃ d ∈ D ∪ V, a ∣ d + 1 := by
    rcases Finset.mem_union.mp ha with haD | haV
    · rcases hDCover a haD with hFive | hSixtyOne | haS | ⟨d, hdD, hDiv⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (hAvailableOrSupplied a (Finset.mem_union_left _ haS)))
      · exact Or.inr (Or.inr (Or.inr ⟨d, Finset.mem_union_left _ hdD, hDiv⟩))
    · exact Or.inr (Or.inr (hAvailableOrSupplied a (Finset.mem_union_right _ haV)))
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hLast
  obtain ⟨a,j,ha,F,hF,hEq⟩ :=
    successor_shape_for_core hP hBalance hm4 he4 hDV hFree hNo11 hCover hqP hqOut
      (fun a ha ha2 ha11 hd => hJoin.symm ▸ hFactors a ha ha2 ha11 hd)
  let J := F ∩ V
  have hJV : J ⊆ V := Finset.inter_subset_right
  have hJF : J ⊆ F := Finset.inter_subset_left
  have hFloor (d : ℕ) (hd : d ∈ J) : 25364273089539473407 ≤ d := by
    have hdT := hUT (Finset.mem_of_mem_erase (hJV hd))
    exact (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP d
      (Finset.mem_sdiff.mp hdT).1 (Finset.mem_sdiff.mp hdT).2).1
  have hLower : (25364273089539473407 : ℕ) ^ J.card ≤ ∏ d ∈ F, d := by
    have hJLower : (25364273089539473407 : ℕ) ^ J.card ≤ ∏ d ∈ J, d := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' hFloor
    exact hJLower.trans (Finset.prod_le_prod_of_subset_of_one_le' hJF
      (fun d hd _ => (hP d (hDV (hFree (hF hd)))).1.pos))
  have hWeighted : 2 ^ a * 11 ^ j * (25364273089539473407 : ℕ) ^ J.card ≤ q + 1 := by
    rw [hEq]
    exact Nat.mul_le_mul_left _ hLower
  have hJCount : J.card ≤ 2 := by
    by_contra! hMany
    have hLo := Nat.pow_le_pow_right (by decide : 0 < (25364273089539473407 : ℕ)) hMany
    have hHi : (25364273089539473407 : ℕ) ^ J.card ≤ q + 1 :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2 : ℕ) ^ a * 11 ^ j)).trans hWeighted
    have hComparison : (10 : ℕ) ^ 45 + 1 < (25364273089539473407 : ℕ) ^ 3 := by decide +kernel
    omega
  exact ⟨a,j,ha,F,hF,hJCount,hWeighted,hEq⟩

private theorem near_last_small_prime_factors {n b q : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    q ∈ T \ U → (∀ a ∈ T \ U, q ≤ a) →
      ∀ a : ℕ, a.Prime → a ≠ 2 → a ≠ 11 → a ∣ q + 1 → a ∈ C ∪ U := by
  intro P C T hqT hqMin
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSet : P \ (C ∪ U) = T \ U := by
    ext p
    simp [T, Finset.mem_sdiff, not_or, and_assoc]
  have hqP : q ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hqT).1).1
  have hFloor (p : ℕ) (hp : p ∈ P) (hpOut : p ∉ C ∪ U) : q ≤ p :=
    hqMin p (hSet ▸ Finset.mem_sdiff.mpr ⟨hp, hpOut⟩)
  have hHi : q + 1 < 2 * q := by
    have := (hP q hqP).1.two_le
    omega
  exact factors_in_core_of_lt_twice_floor hP hBalance hFloor hqP hHi

/-- The smallest prime beyond the prefix uses at most two of its prior
non-close exteriors in its successor. The factors already supplied inside
the core and prefix are removed from the available set. -/
theorem core45_near_last_small_successor {n b c q : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    U ⊆ T → c ∈ U → q ∈ T \ U → (∀ a ∈ T \ U, q ≤ a) →
    q ≤ 10 ^ 45 →
      ∃ a j : ℕ, 0 < a ∧ ∃ F ⊆ nearLastSmallAvailableFactors b c U,
        (F ∩ U.erase c).card ≤ 2 ∧
        2 ^ a * 11 ^ j * (25364273089539473407 : ℕ) ^ (F ∩ U.erase c).card ≤ q + 1 ∧
        q + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d := by
  intro P C T hUT hcU hqT hqMin hqHi
  exact near_last_small_successor_of_factors h hS hm4 he4 hb hCore hc
    hUT hcU hqT (near_last_small_prime_factors h hS hb hCore hqT hqMin) hqHi

/-- A seed divisor whose successor is supported by the core and a given
exterior set uses at most two non-close exterior factors. -/
theorem core45_near_last_small_seed_successor_of_factors {n b c q : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let m := padicValNat 2 n
    let e := n.factorization 11
    U ⊆ T → c ∈ U → q ∈ T \ U →
    (∀ a : ℕ, a.Prime → a ≠ 2 → a ≠ 11 → a ∣ q + 1 → a ∈ C ∪ U) →
    q ≤ 10 ^ 45 → (q ∣ 2 ^ m + 1 ∨ q ∣ 1 + 11 ^ e) →
      ∃ j ≤ 42, ∃ F ⊆ availableFactors b c ∪ U.erase c,
        (F ∩ U.erase c).card ≤ 2 ∧ q + 1 = 2 * 11 ^ j * ∏ d ∈ F, d := by
  intro P C T m e hUT hcU hqT hFactors hqHi hSeed
  obtain ⟨a,j,ha,F,hF,hJCount,_,hEq⟩ :=
    near_last_small_successor_of_factors h hS hm4 he4 hb hCore hc hUT hcU hqT hFactors hqHi
  have hFSub : F ⊆ availableFactors b c ∪ U.erase c := hF.trans (Finset.filter_subset _ _)
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hqP : q ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hqT).1).1
  have hqPrime := (hP q hqP).1
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hWeight : padicValNat 2 (q + 1) = 1 := by
    rcases hSeed with hB | hE
    · exact binary_weight_of_even_seed hqPrime (hP q hqP).2 (by omega) hB
    · exact binary_weight_of_even_seed hqPrime (hP q hqP).2 (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hE)
  have hDvd : (2 : ℕ) ^ a ∣ q + 1 := by
    rw [hEq]
    exact (dvd_mul_right (2 ^ a) (11 ^ j)).trans (dvd_mul_right _ _)
  have hA : a ≤ (q + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp hDvd
  rw [Nat.factorization_def _ Nat.prime_two, hWeight] at hA
  have haOne : a = 1 := by omega
  rw [haOne, pow_one] at hEq
  have hProd : 0 < ∏ d ∈ F, d := Nat.pos_of_ne_zero fun hZero => by
    rw [hZero, Nat.mul_zero] at hEq
    exact Nat.succ_ne_zero q hEq
  have hJ : j ≤ 42 := by
    by_contra! hTooBig
    have hLo : 2 * 11 ^ 43 ≤ (2 : ℕ) * 11 ^ j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hTooBig)
    have hHi : 2 * 11 ^ j ≤ q + 1 := hEq ▸ Nat.le_mul_of_pos_right _ hProd
    have hBound : (10 : ℕ) ^ 45 + 1 < 2 * 11 ^ 43 := by decide +kernel
    omega
  exact ⟨j,hJ,F,hFSub,hJCount,hEq⟩

/-- A seed divisor at the last small position has one factor of two in
its successor and uses at most two prior non-close exterior factors. -/
theorem core45_near_last_small_seed_successor {n b c q : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let m := padicValNat 2 n
    let e := n.factorization 11
    U ⊆ T → c ∈ U → q ∈ T \ U → (∀ a ∈ T \ U, q ≤ a) →
    q ≤ 10 ^ 45 → (q ∣ 2 ^ m + 1 ∨ q ∣ 1 + 11 ^ e) →
      ∃ j ≤ 42, ∃ F ⊆ availableFactors b c ∪ U.erase c,
        (F ∩ U.erase c).card ≤ 2 ∧ q + 1 = 2 * 11 ^ j * ∏ d ∈ F, d := by
  intro P C T m e hUT hcU hqT hqMin hqHi hSeed
  exact core45_near_last_small_seed_successor_of_factors h hS hm4 he4 hb hCore hc
    hUT hcU hqT (near_last_small_prime_factors h hS hb hCore hqT hqMin) hqHi hSeed

#print axioms core45_near_last_small_successor
#print axioms core45_near_last_small_seed_successor_of_factors
#print axioms core45_near_last_small_seed_successor

end OMA.Erdos1052Z11NearLastSmallSeedSuccessor
