import Erdos1052Z11FarTenthSuccessorShape
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11BinaryHalfModEight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLastSmallElevenSuccessor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 9000000

private theorem factor_product_mod_three {F : Finset ℕ} (h : ∀ d ∈ F, d % 3 = 1) :
    (∏ d ∈ F, d) % 3 = 1 := by
  induction F using Finset.induction_on with
  | empty => decide
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, h a (Finset.mem_insert_self _ _),
      ih (fun d hd => h d (Finset.mem_insert_of_mem hd))]

private theorem even_eleven_coefficient {q j : ℕ} {F : Finset ℕ}
    (hq : q % 3 = 1) (hF : ∀ d ∈ F, d % 3 = 1)
    (hEq : q + 1 = 2 * 11 ^ j * ∏ d ∈ F, d) : j % 2 = 0 := by
  by_contra hEven
  have hJ : j = 2 * (j / 2) + 1 := by omega
  have hOdd : (11 : ℕ) ^ j ≡ 2 [MOD 3] := by
    conv_lhs => rw [hJ, pow_add, pow_mul, pow_one]
    simpa only [one_pow, one_mul] using
      (((by decide : (11 : ℕ) ^ 2 ≡ 1 [MOD 3]).pow (j / 2)).mul
        (by decide : (11 : ℕ) ≡ 2 [MOD 3]))
  have hMod : 2 * 11 ^ j * (∏ d ∈ F, d) ≡ 2 * 2 * 1 [MOD 3] :=
    ((Nat.ModEq.refl 2).mul hOdd).mul (by exact factor_product_mod_three hF)
  have hBad : (q + 1) % 3 = 1 := hEq ▸ hMod
  omega

private theorem successor_size_bounds {j d r : ℕ} (hParity : j % 2 = 0)
    (hBound : 2 * 11 ^ j * (58922351164924629223 : ℕ) ^ d * 907039141 ^ r ≤ 10 ^ 45 + 1) :
    j ≤ 42 ∧ d ≤ 2 ∧
      (d = 1 → r ≤ 2 ∧ j ≤ 22 ∧ (0 < r → j ≤ 14) ∧ (r = 2 → j ≤ 6)) ∧
      (d = 2 → r = 0 ∧ j ≤ 4) := by
  have lower {j' d' r' : ℕ} (hj : j' ≤ j) (hd : d' ≤ d) (hr : r' ≤ r) :
      2 * 11 ^ j' * (58922351164924629223 : ℕ) ^ d' * 907039141 ^ r' ≤ 10 ^ 45 + 1 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj))
      (Nat.pow_le_pow_right (by decide) hd)) (Nat.pow_le_pow_right (by decide) hr)).trans hBound
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact (by decide +kernel : ¬ 2 * 11 ^ 43 * (58922351164924629223 : ℕ) ^ 0 * 907039141 ^ 0 ≤
      10 ^ 45 + 1) (lower h (Nat.zero_le _) (Nat.zero_le _))
  · by_contra! h
    exact (by decide +kernel : ¬ 2 * 11 ^ 0 * (58922351164924629223 : ℕ) ^ 3 * 907039141 ^ 0 ≤
      10 ^ 45 + 1) (lower (Nat.zero_le _) h (Nat.zero_le _))
  · intro hOne
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra! h
      exact (by decide +kernel : ¬ 2 * 11 ^ 0 * (58922351164924629223 : ℕ) ^ 1 * 907039141 ^ 3 ≤
        10 ^ 45 + 1) (lower (Nat.zero_le _) hOne.ge h)
    · by_contra! h
      exact (by decide +kernel : ¬ 2 * 11 ^ 24 * (58922351164924629223 : ℕ) ^ 1 * 907039141 ^ 0 ≤
        10 ^ 45 + 1) (lower (by omega) hOne.ge (Nat.zero_le _))
    · intro hPos
      by_contra! h
      exact (by decide +kernel : ¬ 2 * 11 ^ 16 * (58922351164924629223 : ℕ) ^ 1 * 907039141 ^ 1 ≤
        10 ^ 45 + 1) (lower (by omega) hOne.ge hPos)
    · intro hTwo
      by_contra! h
      exact (by decide +kernel : ¬ 2 * 11 ^ 8 * (58922351164924629223 : ℕ) ^ 1 * 907039141 ^ 2 ≤
        10 ^ 45 + 1) (lower (by omega) hOne.ge hTwo.ge)
  · intro hTwo
    constructor
    · by_contra! h
      exact (by decide +kernel : ¬ 2 * 11 ^ 0 * (58922351164924629223 : ℕ) ^ 2 * 907039141 ^ 1 ≤
        10 ^ 45 + 1) (lower (Nat.zero_le _) hTwo.ge (by omega))
    · by_contra! h
      exact (by decide +kernel : ¬ 2 * 11 ^ 5 * (58922351164924629223 : ℕ) ^ 2 * 907039141 ^ 0 ≤
        10 ^ 45 + 1) (lower h hTwo.ge (Nat.zero_le _))

/-- The last small exterior with binary successor weight one can only use
unused prime factors from its core and earlier exteriors. -/
theorem far_last_small_successor_of_weight_one {n b q : ℕ} {V : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    V ⊆ T → (∀ d ∈ V, 58922351164924629223 ≤ d) → q ∈ T \ V →
    (∀ d ∈ T \ V, q ≤ d) → q ≤ 10 ^ 45 → padicValNat 2 (q + 1) = 1 →
      ∃ (j : ℕ) (D R : Finset ℕ), j ≤ 42 ∧ j % 2 = 0 ∧ D ⊆ V ∧ R ⊆ free b ∧
        D.card ≤ 2 ∧
        (D.card = 1 → R.card ≤ 2 ∧ j ≤ 22 ∧ (0 < R.card → j ≤ 14) ∧ (R.card = 2 → j ≤ 6)) ∧
        (D.card = 2 → R = ∅ ∧ j ≤ 4) ∧
        (∀ d ∈ D ∪ R, ∀ r ∈ C ∪ V, ¬ d ∣ r + 1) ∧
        q + 1 = 2 * 11 ^ j * (∏ d ∈ D, d) * (∏ d ∈ R, d) := by
  intro P C T hVT hFloorV hqT hqMin hqHi hWeight
  classical
  obtain ⟨hP,hBalance,hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  obtain ⟨hFree,hNo11,hCover⟩ := free_data b hb
  let A := (free b ∪ V).filter (fun d => ∀ r ∈ C ∪ V, ¬ d ∣ r + 1)
  have hVP : V ⊆ P := hVT.trans Finset.sdiff_subset
  have hA : A ⊆ free b ∪ V := Finset.filter_subset _ _
  have hCV : C ∪ V ⊆ P := Finset.union_subset hCP hVP
  have hAFree : A ⊆ C ∪ V := hA.trans (Finset.union_subset_union hFree (Finset.Subset.refl V))
  have hNo11A : 11 ∉ A := by
    intro hMem
    rcases Finset.mem_union.mp (hA hMem) with h11F | h11V
    · exact hNo11 h11F
    · have h11P := hVP h11V
      simp [P] at h11P
  have hAvailableOrSupplied (d : ℕ) (hd : d ∈ free b ∪ V) :
      d ∈ A ∨ ∃ r ∈ C ∪ V, d ∣ r + 1 := by
    by_cases hUnused : ∀ r ∈ C ∪ V, ¬ d ∣ r + 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hd,hUnused⟩)
    · push Not at hUnused
      exact Or.inr hUnused
  have hCoverAll (d : ℕ) (hd : d ∈ C ∪ V) :
      d = 5 ∨ d = 61 ∨ d ∈ A ∨ ∃ r ∈ C ∪ V, d ∣ r + 1 := by
    rcases Finset.mem_union.mp hd with hdC | hdV
    · rcases hCover d hdC with hFive | hSixtyOne | hdFree | ⟨r,hr,hdvd⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (hAvailableOrSupplied d (Finset.mem_union_left _ hdFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨r,Finset.mem_union_left _ hr,hdvd⟩))
    · exact Or.inr (Or.inr (hAvailableOrSupplied d (Finset.mem_union_right _ hdV)))
  have hSet : P \ (C ∪ V) = T \ V := by
    ext d
    simp only [T,Finset.mem_sdiff,Finset.mem_union]
    tauto
  obtain ⟨hqP,hqOut⟩ := Finset.mem_sdiff.mp (hSet.symm ▸ hqT)
  have hqPrime := (hP q hqP).1
  have hFactors := factors_in_core_of_lt_twice_floor hP hBalance
    (fun d hdP hdOut => hqMin d (hSet ▸ Finset.mem_sdiff.mpr ⟨hdP,hdOut⟩))
    hqP (by have := hqPrime.two_le; omega : q + 1 < 2 * q)
  obtain ⟨a,j,ha,F,hF,hEq⟩ :=
    successor_shape_for_core hP hBalance hm4 he4 hCV hAFree hNo11A hCoverAll hqP hqOut hFactors
  have hDv : (2 : ℕ) ^ a ∣ q + 1 := by
    rw [hEq]
    exact (dvd_mul_right (2 ^ a) (11 ^ j)).trans (dvd_mul_right _ _)
  have hAHi := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp hDv
  rw [Nat.factorization_def _ Nat.prime_two, hWeight] at hAHi
  rw [show a = 1 by omega,pow_one] at hEq
  have hExteriorMod := core45_exterior_mod_three h hS hm4 hb hCore
  have hCoreMod : ∀ b ∈ partners, ∀ d ∈ free b, d % 3 = 1 := by decide +kernel
  have hFMod (d : ℕ) (hd : d ∈ F) : d % 3 = 1 :=
    (Finset.mem_union.mp (hA (hF hd))).elim (hCoreMod b hb d)
      (fun hdV => hExteriorMod d (hVT hdV))
  have hjEven := even_eleven_coefficient (hExteriorMod q (Finset.mem_sdiff.mp hqT).1) hFMod hEq
  let D := F ∩ V
  let R := F \ V
  have hDV : D ⊆ V := Finset.inter_subset_right
  have hRF (d : ℕ) (hd : d ∈ R) : d ∈ free b :=
    (Finset.mem_union.mp (hA (hF (Finset.mem_sdiff.mp hd).1))).resolve_right
      (Finset.mem_sdiff.mp hd).2
  have hSplit : F = D ∪ R := by
    ext d
    simp only [D,R,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hDis : Disjoint D R := Finset.disjoint_left.mpr fun d hdD hdR =>
    (Finset.mem_sdiff.mp hdR).2 (hDV hdD)
  rw [hSplit,Finset.prod_union hDis,← Nat.mul_assoc] at hEq
  have hPMin : (58922351164924629223 : ℕ) ^ D.card ≤ ∏ d ∈ D, d := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun d hd => hFloorV d (hDV hd)
  have hRMin : (907039141 : ℕ) ^ R.card ≤ ∏ d ∈ R, d := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun d hd => free_lower b hb d (hRF d hd)
  have hBound : 2 * 11 ^ j * (58922351164924629223 : ℕ) ^ D.card * 907039141 ^ R.card ≤
      10 ^ 45 + 1 := calc
    _ ≤ 2 * 11 ^ j * (∏ d ∈ D, d) * (∏ d ∈ R, d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hPMin) hRMin
    _ = q + 1 := hEq.symm
    _ ≤ 10 ^ 45 + 1 := by omega
  obtain ⟨hj,hD,hK1,hK2⟩ := successor_size_bounds hjEven hBound
  have hUnused (d : ℕ) (hd : d ∈ D ∪ R) : ∀ r ∈ C ∪ V, ¬ d ∣ r + 1 :=
    (Finset.mem_filter.mp (hF (hSplit.symm ▸ hd))).2
  exact ⟨j,D,R,hj,hjEven,hDV,hRF,hD,hK1,
    fun hd => ⟨Finset.card_eq_zero.mp (hK2 hd).1,(hK2 hd).2⟩,hUnused,hEq⟩

/-- The least exterior beyond the prefix, when it divides the eleven seed,
has a successor using only unused factors of the core and prefix. -/
theorem far_last_small_eleven_successor {n b q : ℕ} {V : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    V ⊆ T → (∀ d ∈ V, 58922351164924629223 ≤ d) → q ∈ T \ V →
    (∀ d ∈ T \ V, q ≤ d) → q ≤ 10 ^ 45 → q ∣ 1 + 11 ^ n.factorization 11 →
      ∃ (j : ℕ) (D R : Finset ℕ), j ≤ 42 ∧ j % 2 = 0 ∧ D ⊆ V ∧ R ⊆ free b ∧
        D.card ≤ 2 ∧
        (D.card = 1 → R.card ≤ 2 ∧ j ≤ 22 ∧ (0 < R.card → j ≤ 14) ∧ (R.card = 2 → j ≤ 6)) ∧
        (D.card = 2 → R = ∅ ∧ j ≤ 4) ∧
        (∀ d ∈ D ∪ R, ∀ r ∈ C ∪ V, ¬ d ∣ r + 1) ∧
        q + 1 = 2 * 11 ^ j * (∏ d ∈ D, d) * (∏ d ∈ R, d) := by
  intro P C T hVT hFloorV hqT hqMin hqHi hqSeed
  have hqP : q ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hqT).1).1
  have hqErase := Finset.mem_of_mem_filter _ hqP
  have hqFacts := Finset.mem_erase.mp hqErase
  have hWeight := binary_weight_of_even_seed (Nat.prime_of_mem_primeFactors hqFacts.2) hqFacts.1
    (by omega : n.factorization 11 % 2 = 0) (by simpa only [Nat.add_comm] using hqSeed)
  exact far_last_small_successor_of_weight_one h hS hm4 he4 hb hCore hVT hFloorV hqT hqMin hqHi hWeight

#print axioms far_last_small_successor_of_weight_one
#print axioms far_last_small_eleven_successor

end OMA.Erdos1052Z11FarLastSmallElevenSuccessor
