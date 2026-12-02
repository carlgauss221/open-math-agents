import Erdos1052Z11FarPrimeElevenSuccessorExclusions
import Erdos1052Z11FarTenAvoidBothSeeds
import Erdos1052Z11FarLastSmallElevenSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineElevenSeedNoSmallFactor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarTenAvoidBothSeeds (core45_far_nine_seed_small_support_card_le_one)
open OMA.Erdos1052Z11FarLastSmallElevenSuccessor (far_last_small_eleven_successor)
open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeList far_tenth_shape_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarTwoParentShortBlock (far_nine_mem_tenth_shape)
open OMA.Erdos1052Z11FarTenthPrimeCandidates (farTenthPrimeCandidates far_tenth_prime_candidate_mem)
open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)
open OMA.Erdos1052Z11NearElevenWideRemainingWindow (core45_nine_eleven_half_in_wide_prime_window)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorExclusions
  (far_prime_eleven_core_only_avoids far_prime_eleven_one_parent_avoids far_prime_eleven_two_parents_avoids)
open private pair_in_increasing_order from Erdos1052Z11FarNineCompositeLastSmallOneExterior

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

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
  intro P T S G e hCount hNine p hpS hpRaw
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
  have hpNotV : p ∉ V := fun hpV => (hAvoid p hpV).2 hpRaw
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
  let t := e / 2
  have ht : t ∈ nearElevenWidePrimeRange 191 245627 :=
    core45_nine_eleven_half_in_wide_prime_window h hS hm4 he4 hb hCore hCount hNine
  have he : 2 * t = e := by change e % 4 = 2 at he4; dsimp only [t]; omega
  have hpPower : p ∣ 1 + 11 ^ (2 * t) := by rw [he]; exact hpRaw
  obtain ⟨j,D,R,hj,hjEven,hDV,hR,hDHi,hOne,hTwo,_,hShape⟩ :=
    far_last_small_eleven_successor h hS hm4 he4 hb hCore hVT hFloor
      (Finset.mem_sdiff.mpr ⟨hpT,hpNotV⟩) hpMin hpHi hpRaw
  have hCases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
  rcases hCases with hZero | hSingle | hPairCard
  · have hEmpty := Finset.card_eq_zero.mp hZero
    simp only [hEmpty,Finset.prod_empty,mul_one] at hShape
    exact far_prime_eleven_core_only_avoids hb (hPrime p hpT) hpLo hpHi ht hj hjEven hR hShape hpPower
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hSingle
    have haV : a ∈ V := hDV (ha.symm ▸ Finset.mem_singleton_self a)
    obtain ⟨hRCard,hj22,hj14,hj6⟩ := hOne hSingle
    rw [ha,Finset.prod_singleton] at hShape
    exact far_prime_eleven_one_parent_avoids hb (hPrime p hpT) hpLo hpHi ht hjEven
      (hRefined a haV) (hFloor a haV) hR hRCard hj22 hj14 hj6 hShape hpPower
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
    exact far_prime_eleven_two_parents_avoids (hPrime p hpT) hpLo hpHi ht hj4 hjEven
      (hUCatalog a haU) (hRefined c hcV) hAC hpShape hpPower

#print axioms core45_far_nine_eleven_seed_has_no_small_factor

end OMA.Erdos1052Z11FarNineElevenSeedNoSmallFactor
