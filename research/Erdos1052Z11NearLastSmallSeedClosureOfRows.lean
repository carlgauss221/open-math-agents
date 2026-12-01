import Erdos1052Z11NearLastSmallCompositeRows
import Erdos1052Z11NearBothSeedPrefixesOfSevenLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearLastSmallSeedClosureOfRows

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearEightLargeActualNinth
  (core45_near_eighteen_ten_small_catalog core45_near_seven_large_least_remaining_small)
open OMA.Erdos1052Z11NearEighteenBinaryPrefixExclusion (near_eighteen_prefix_prime_not_dvd_binary)
open OMA.Erdos1052Z11NearSevenLargeElevenPrefixExclusion
  (core45_near_prefix_prime_not_dvd_eleven_at_seven_large)
open OMA.Erdos1052Z11NearExponentCatalogOfSevenLarge (core45_near_exponent_catalog_of_seven_large)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (core45_near_last_small_seed_successor)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers
  (lastSmallSuccessorCap near_last_small_multiplier_mem)
open OMA.Erdos1052Z11NearLastSmallParentProducts
  (exteriorFloor near_last_parent_mem near_last_small_parent_product_mem)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck
  (nearLastSmallSeedCheck not_dvd_either_seed_of_last_small_check)
open OMA.Erdos1052Z11NearLastSmallCompositeRows (LastSmallPrimeRows)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 17000
set_option maxHeartbeats 1100000

/-- The checked successor rows eliminate all small seed divisors in the
close profiles with seven large exteriors. -/
theorem core45_near_small_avoid_both_seeds_of_last_rows {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hRows : ∀ j ≤ 42, LastSmallPrimeRows b c j) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → G.card = 7 → ∀ p ∈ S, (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e) := by
  intro P T S G m e hCount hG
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨U, hUT, hUCard, hcU, hSmall, hCatalog⟩ :=
    core45_near_eighteen_ten_small_catalog h hS hm4 he4 hb hCore hc hcD hCount
  have hUS : U ⊆ S := fun p hp =>
    Finset.mem_filter.mpr ⟨hUT hp, (hSmall p hp).le.trans (by decide)⟩
  obtain ⟨q, hq, hqHi, hqMin, hqOnly⟩ :=
    core45_near_seven_large_least_remaining_small h hS hm4 he4 hb hCore hc hcD hCount hG hUS hUCard
  obtain ⟨_, _, hsPrime, hsMem, heLo, heHi, ht⟩ :=
    core45_near_exponent_catalog_of_seven_large h hS hm4 he4 hb hCore hc hcD hCount hG
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change 382 ≤ e at heLo
  change e ≤ 124634 at heHi
  have hm : 2 * (m / 2) = m := by omega
  have he : 2 * (e / 2) = e := by omega
  have hsOdd : Odd (m / 2) := Nat.odd_iff.mpr (by omega)
  have htCases : (e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2 :=
    ht.elim (fun hp => Or.inl hp.1) Or.inr
  have hNoLast : ¬ (q ∣ 2 ^ m + 1 ∨ q ∣ 1 + 11 ^ e) := by
    intro hSeed
    obtain ⟨j,hj,F,hF,hFCard,hShape⟩ :=
      core45_near_last_small_seed_successor h hS hm4 he4 hb hCore hc hUT hcU hq hqMin hqHi hSeed
    let V := U.erase c
    let H := F ∩ V
    let A := F \ V
    have hCoreFactors : A ⊆ availableFactors b c := fun d hd =>
      (Finset.mem_union.mp (hF (Finset.mem_sdiff.mp hd).1)).resolve_right
        (Finset.mem_sdiff.mp hd).2
    have hEarlier (d : ℕ) (hd : d ∈ H) : d ∈
        OMA.Erdos1052Z11NearLastSmallParentProducts.lastSmallParentList :=
      near_last_parent_mem (hCatalog d (Finset.mem_of_mem_erase (Finset.mem_inter.mp hd).2))
    have hDisj : Disjoint A H := Finset.disjoint_left.mpr
      (fun d hdA hdH => (Finset.mem_sdiff.mp hdA).2 (Finset.mem_inter.mp hdH).2)
    have hUnion : A ∪ H = F := by
      ext x
      simp only [A,H,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
      constructor
      · exact fun hx => hx.elim And.left And.left
      · intro hx
        by_cases hxV : x ∈ V
        · exact Or.inr ⟨hx,hxV⟩
        · exact Or.inl ⟨hx,hxV⟩
    have hProd : (∏ d ∈ F,d) = (∏ d ∈ A,d) * ∏ d ∈ H,d := by
      rw [← hUnion, Finset.prod_union hDisj]
    let M := 2 * 11 ^ j * ∏ d ∈ A,d
    let D := ∏ d ∈ H,d
    have hEq : q + 1 = M * D := by
      rw [hShape,hProd]
      simp only [M,D,mul_assoc]
    have hCap : M * D ≤ lastSmallSuccessorCap := by
      rw [← hEq]
      exact Nat.add_le_add_right hqHi 1
    have hMpos : 0 < M := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hEq
      omega
    have hDpos : 0 < D := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hEq
      omega
    have hM := near_last_small_multiplier_mem hb hc hCoreFactors
      ((Nat.le_mul_of_pos_right M hDpos).trans hCap)
    have hD := near_last_small_parent_product_mem hMpos hEarlier hFCard hCap
    obtain ⟨hqP,hqC⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1
    have hqPrime := (hP q hqP).1
    have hEq' : M * D - 1 = q := by omega
    have hCheck : nearLastSmallSeedCheck q = true := by
      simpa only [hEq'] using hRows j hj M hM D hD (hEq'.symm ▸ hqPrime)
    have hFloor : exteriorFloor ≤ q :=
      (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCoreP q hqP hqC).1
    have hResult := not_dvd_either_seed_of_last_small_check (hP q hqP).1 hFloor hsOdd
      hsMem (by omega) (by omega) htCases hCheck
    rw [hm,he] at hResult
    exact hSeed.elim hResult.1 hResult.2
  intro p hp
  by_cases hpU : p ∈ U
  · have hpP : p ∈ P := (Finset.mem_sdiff.mp (hUT hpU)).1
    have hpPrime := (hP p hpP).1
    constructor
    · rw [← hm]
      exact near_eighteen_prefix_prime_not_dvd_binary (hCatalog p hpU) hsMem hpPrime hsPrime hsOdd
    · exact core45_near_prefix_prime_not_dvd_eleven_at_seven_large h hS hm4 he4 hb hCore hc hcD
        hCount hG hpPrime (hCatalog p hpU)
  · have hpEq := Finset.mem_singleton.mp (hqOnly ▸ Finset.mem_sdiff.mpr ⟨hp,hpU⟩)
    rw [hpEq]
    exact ⟨fun hd => hNoLast (Or.inl hd), fun hd => hNoLast (Or.inr hd)⟩

#print axioms core45_near_small_avoid_both_seeds_of_last_rows

end OMA.Erdos1052Z11NearLastSmallSeedClosureOfRows
