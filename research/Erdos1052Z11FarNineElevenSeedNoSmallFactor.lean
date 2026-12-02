import Erdos1052Z11FarLastSmallSeedRowCoverage
import Erdos1052Z11FarPrimeElevenSuccessorExclusions
import Erdos1052Z11FarTenAvoidBothSeeds
import Erdos1052Z11FarLastSmallElevenSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineElevenSeedNoSmallFactor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarTenAvoidBothSeeds (core45_far_nine_seed_small_support_card_le_one)
open OMA.Erdos1052Z11FarLastSmallElevenSuccessor (far_last_small_successor_of_weight_one)
open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeList far_tenth_shape_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarTwoParentShortBlock (far_nine_mem_tenth_shape)
open OMA.Erdos1052Z11FarTenthPrimeCandidates (farTenthPrimeCandidates far_tenth_prime_candidate_mem)
open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)
open OMA.Erdos1052Z11NearElevenWideRemainingWindow (core45_nine_eleven_half_in_wide_prime_window)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarTwoParentRowCheck (farTwoParentFirstCandidates)
open OMA.Erdos1052Z11FarLastSmallSeedRowCoverage
  (farCoreOnlySeedRow farOneParentSeedRow farTwoParentSeedRow
    far_core_only_seed_check far_one_parent_seed_check far_two_parent_seed_check)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck
  (farPrimeElevenSuccessorCheck far_prime_eleven_successor_check_sound)
open OMA.Erdos1052Z11FarPrimeElevenCoreOnlyRows (far_prime_eleven_core_only_rows)
open OMA.Erdos1052Z11FarPrimeElevenNoCoreRows (far_prime_eleven_rows_no_core)
open OMA.Erdos1052Z11FarPrimeElevenOneCoreRows (far_prime_eleven_rows_one_core)
open OMA.Erdos1052Z11FarPrimeElevenTwoCoreRows (far_prime_eleven_rows_two_core)
open OMA.Erdos1052Z11FarPrimeElevenTwoParentRows (far_prime_eleven_rows_two_parent)
open private pair_in_increasing_order from Erdos1052Z11FarNineCompositeLastSmallOneExterior

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- A small divisor of either seed in the far profile passes the checked
successor rows for its core and earlier exteriors. -/
theorem core45_far_nine_small_seed_factor_check {n b seed : ℕ} {check : ℕ → Bool}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hSeed : seed = 2 ^ padicValNat 2 n + 1 ∨ seed = 1 + 11 ^ n.factorization 11)
    (hCoreRows : ∀ j, j ≤ 42 → j % 2 = 0 → farCoreOnlySeedRow check b j = true)
    (hNoCore : ∀ j, j ≤ 22 → j % 2 = 0 →
      (farOneParentMultiplierRows 0 j).all (farOneParentSeedRow check j) = true)
    (hOneCore : ∀ j, j ≤ 14 → j % 2 = 0 →
      (farOneParentMultiplierRows 1 j).all (farOneParentSeedRow check j) = true)
    (hTwoCore : ∀ j, j ≤ 6 → j % 2 = 0 →
      (farOneParentMultiplierRows 2 j).all (farOneParentSeedRow check j) = true)
    (hTwoParents : ∀ j, j ≤ 4 → j % 2 = 0 →
      (farTwoParentFirstCandidates j).all (farTwoParentSeedRow check j) = true) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → ∀ p ∈ S, p ∣ seed → 58922351164924629223 ≤ p ∧ check p = true := by
  intro P T S G hCount hNine p hpS hpRaw
  obtain ⟨⟨U,hUS,_,hUCatalog,x,hxS,hxCatalog,hOrder,hxMin,hLeftCard,hAvoid⟩,_⟩ :=
    core45_far_nine_seed_small_support_card_le_one h hS hm4 he4 hb hCore hAbsent hCount hNine
  let V := insert x U
  have hVS : V ⊆ S := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxS).1,hUS⟩
  have hVT : V ⊆ T := hVS.trans (Finset.filter_subset _ _)
  have hPrime (q : ℕ) (hq : q ∈ T) : q.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hq).1))
  have hCat (q : ℕ) (hq : q ∈ V) : q ∈ farTenthShapeList := by
    rcases Finset.mem_insert.mp hq with rfl | hqU
    · exact hxCatalog
    · exact far_nine_mem_tenth_shape (hUCatalog q hqU)
  have hFloor (q : ℕ) (hq : q ∈ V) : 58922351164924629223 ≤ q :=
    ((CoreTree.valid_spec far_tenth_shape_tree_valid).2.2 q (hCat q hq)).1
  have hRefined (q : ℕ) (hq : q ∈ V) : q ∈ farTenthPrimeCandidates :=
    far_tenth_prime_candidate_mem (hPrime q (hVT hq)) (hCat q hq)
  have hpNotV : p ∉ V := by
    intro hpV
    rcases hSeed with hEq | hEq
    · exact (hAvoid p hpV).1 (hEq ▸ hpRaw)
    · exact (hAvoid p hpV).2 (hEq ▸ hpRaw)
  have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpS
  have hpNotU : p ∉ U := fun hpU => hpNotV (Finset.mem_insert_of_mem hpU)
  have hpLo := (hFloor x (Finset.mem_insert_self _ _)).trans (hxMin p (Finset.mem_sdiff.mpr ⟨hpT,hpNotU⟩))
  have hpHi : p ≤ 10 ^ 45 := (Finset.mem_filter.mp hpS).2
  have hpIn : p ∈ S \ V := Finset.mem_sdiff.mpr ⟨hpS,hpNotV⟩
  have hOnly : S \ V = {p} := by
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hLeftCard
    have hpq : p = q := Finset.mem_singleton.mp (hq ▸ hpIn)
    exact hpq.symm ▸ hq
  have hpMin (q : ℕ) (hq : q ∈ T \ V) : p ≤ q := by
    obtain ⟨hqT,hqNotV⟩ := Finset.mem_sdiff.mp hq
    by_cases hqSmall : q ≤ 10 ^ 45
    · have hqLeft : q ∈ S \ V := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hqT,hqSmall⟩,hqNotV⟩
      exact (Finset.mem_singleton.mp (hOnly ▸ hqLeft)).symm.le
    · omega
  have hpWeight : padicValNat 2 (p + 1) = 1 := by
    have hpNe : p ≠ 2 := by omega
    rcases hSeed with hEq | hEq
    · exact binary_weight_of_even_seed (hPrime p hpT) hpNe
        (by omega : padicValNat 2 n % 2 = 0) (hEq ▸ hpRaw)
    · exact binary_weight_of_even_seed (hPrime p hpT) hpNe
        (by omega : n.factorization 11 % 2 = 0)
        (by simpa only [hEq,Nat.add_comm] using hpRaw)
  obtain ⟨j,D,R,hj,hjEven,hDV,hR,hDHi,hOne,hTwo,_,hShape⟩ :=
    far_last_small_successor_of_weight_one h hS hm4 he4 hb hCore hVT hFloor
      (Finset.mem_sdiff.mpr ⟨hpT,hpNotV⟩) hpMin hpHi hpWeight
  have hCases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
  refine ⟨hpLo, ?_⟩
  rcases hCases with hZero | hSingle | hPairCard
  · have hEmpty := Finset.card_eq_zero.mp hZero
    simp only [hEmpty,Finset.prod_empty,mul_one] at hShape
    exact far_core_only_seed_check (hCoreRows j hj hjEven) hb hpHi hR hShape
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hSingle
    have haV : a ∈ V := hDV (ha.symm ▸ Finset.mem_singleton_self a)
    obtain ⟨hRCard,hj22,hj14,hj6⟩ := hOne hSingle
    rw [ha,Finset.prod_singleton] at hShape
    exact far_one_parent_seed_check (fun h => hNoCore j h hjEven) (fun h => hOneCore j h hjEven)
      (fun h => hTwoCore j h hjEven) hb hpHi (hRefined a haV) (hFloor a haV)
      hR hRCard hj22 hj14 hj6 hShape
  · obtain ⟨a,c,hAC,hPair⟩ := pair_in_increasing_order hPairCard
    obtain ⟨hREmpty,hj4⟩ := hTwo hPairCard
    have haV : a ∈ V := hDV (hPair.symm ▸ Finset.mem_insert_self a {c})
    have hcV : c ∈ V := hDV (hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    have haU : a ∈ U := by
      rcases Finset.mem_insert.mp haV with haX | haU
      · have hcU := (Finset.mem_insert.mp hcV).resolve_left
          (fun hcX => hAC.ne (haX.trans hcX.symm))
        have hcLt := hOrder c hcU
        omega
      · exact haU
    have haNot : a ∉ ({c} : Finset ℕ) := fun haC => hAC.ne (Finset.mem_singleton.mp haC)
    have hpShape : p + 1 = 2 * 11 ^ j * a * c := by
      rw [hShape,hPair,hREmpty,Finset.prod_empty,mul_one,Finset.prod_insert haNot,Finset.prod_singleton]
      exact (Nat.mul_assoc _ _ _).symm
    exact far_two_parent_seed_check (hTwoParents j hj4 hjEven) hpHi
      (hUCatalog a haU) (hRefined c hcV) hAC hpShape

/-- No exterior at most the cutoff divides the eleven seed in the far nine-large profile. -/
theorem core45_far_nine_eleven_seed_has_no_small_factor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 9 → ∀ p ∈ S, ¬ p ∣ 1 + 11 ^ e := by
  intro P T S G e hCount hNine p hpS hRaw
  have hChecked := core45_far_nine_small_seed_factor_check h hS hm4 he4 hb hCore hAbsent
    (check := farPrimeElevenSuccessorCheck) (seed := 1 + 11 ^ e) (Or.inr rfl)
    (fun _ hj hEven => far_prime_eleven_core_only_rows hb hj hEven)
    (fun _ hj hEven => far_prime_eleven_rows_no_core hj hEven)
    (fun _ hj hEven => far_prime_eleven_rows_one_core hj hEven)
    (fun _ hj hEven => far_prime_eleven_rows_two_core hj hEven)
    (fun _ hj hEven => far_prime_eleven_rows_two_parent hj hEven)
    hCount hNine p hpS hRaw
  have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpS
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1))
  let t := e / 2
  have ht : t ∈ nearElevenWidePrimeRange 191 245627 :=
    core45_nine_eleven_half_in_wide_prime_window h hS hm4 he4 hb hCore hCount hNine
  have he : 2 * t = e := by change e % 4 = 2 at he4; dsimp only [t]; omega
  have hpPower : p ∣ 1 + 11 ^ (2 * t) := by rw [he]; exact hRaw
  exact far_prime_eleven_successor_check_sound hpPrime hChecked.1 (Finset.mem_filter.mp hpS).2 ht
    hChecked.2 hpPower

#print axioms core45_far_nine_small_seed_factor_check
#print axioms core45_far_nine_eleven_seed_has_no_small_factor

end OMA.Erdos1052Z11FarNineElevenSeedNoSmallFactor
