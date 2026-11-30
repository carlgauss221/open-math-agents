import Erdos1052Z11NearTenSmallBinaryProduct
import Erdos1052Z11NearSevenSmallExteriorProduct
import Erdos1052Z11NearGroupedSixthSuccessorShapes
import Erdos1052Z11FarSmallBinarySuccessorShapes
import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11NearBinaryOrderArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFirstSmallBinarySources

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11NearTenSmallBinaryProduct (core45_near_counts_and_bounds_of_ten_outside_binary)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_sixth_exterior_cutoff_with_first_min)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11SingleSophieEndpointCatalogs
  (nearSingleSophieEndpointBinaryIndices near_single_sophie_endpoint_binary_index_list_eq)
open OMA.Erdos1052Z11NearBinaryOrderArithmetic (near_endpoint_binary_index_prime_of_mem)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11FarSmallBinarySuccessorShapes (small_binary_successor_shape_for_cover)
open private close_mem_exterior from Erdos1052Z11NearSevenSmallExteriorProduct
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 5500

private theorem prime_and_odd_2557 : Nat.Prime 2557 ∧ Odd (2557 : ℕ) := by
  apply near_endpoint_binary_index_prime_of_mem
  rw [← near_single_sophie_endpoint_binary_index_list_eq, List.mem_toFinset]
  decide +kernel

/-- Ten small nonbinary exteriors in a close profile force the least
remaining small prime to be a divisor of the fixed binary seed, with a
successor supported on the enlarged core and the nine nonbinary primes away
from the close prime. -/
theorem core45_near_first_small_binary_source_cases {n b c : ℕ} {A : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let U := A.erase c
    T.card ≤ 18 → G.card ≤ 5 → A ⊆ S → A.card = 10 → c ∈ A →
    (∀ p ∈ A, ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
    ∃ x : ℕ, 58922351164924629223 ≤ x ∧ x < 10 ^ 45 ∧
      x ∣ 2 ^ 5114 + 1 ∧ (4 * 2557) ∣ x - 1 ∧
      ((∃ (j : ℕ) (F : Finset ℕ), j ≤ 42 ∧ F ⊆ availableFactors b c ∧ F.card ≤ 4 ∧
        x + 1 = 2 * 11 ^ j * ∏ f ∈ F, f) ∨
      (∃ d ∈ U, ∃ (j : ℕ) (F : Finset ℕ), j ≤ 23 ∧ F ⊆ availableFactors b c ∧ F.card ≤ 2 ∧
        x + 1 = 2 * 11 ^ j * d * ∏ f ∈ F, f) ∨
      (∃ d ∈ U, ∃ f ∈ U, d ≠ f ∧ ∃ j ≤ 4, x + 1 = 2 * 11 ^ j * d * f)) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
  let U := A.erase c
  change T.card ≤ 18 → G.card ≤ 5 → A ⊆ S → _
  intro hCount hG hAS hACard hcA hANo
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hcP : c ∈ P := (Finset.mem_sdiff.mp (close_mem_exterior h hb hc hcD)).1
  have hDP : D ⊆ P := Finset.insert_subset hcP hCP
  obtain ⟨hm, _, _, _, hQCard, _, hPartition⟩ :=
    core45_near_counts_and_bounds_of_ten_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG
      ⟨A, hAS, hACard, hANo⟩
  have hRest : S \ A = S ∩ Q := hPartition A hAS hACard hANo
  have hQNE : (S ∩ Q).Nonempty := Finset.card_pos.mp ((by decide : 0 < 3).trans_le hQCard.ge)
  have hNE : (S \ A).Nonempty := hRest.symm ▸ hQNE
  obtain ⟨x, hxRest, hxMinRest⟩ : ∃ x ∈ S \ A, ∀ q ∈ S \ A, x ≤ q :=
    ⟨(S \ A).min' hNE, (S \ A).min'_mem hNE, fun q hq => (S \ A).min'_le q hq⟩
  have hxQ : x ∈ Q := (Finset.mem_inter.mp (hRest ▸ hxRest)).2
  obtain ⟨hxS, hxNoA⟩ := Finset.mem_sdiff.mp hxRest
  obtain ⟨hxT, hxLe⟩ := Finset.mem_filter.mp hxS
  obtain ⟨hxP, hxNoC⟩ := Finset.mem_sdiff.mp hxT
  have hDU : D ∪ U = C ∪ A := by
    ext d
    simp only [D, U, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | hdC) | ⟨_, hdA⟩)
      · exact Or.inr hcA
      · exact Or.inl hdC
      · exact Or.inr hdA
    · rintro (hdC | hdA)
      · exact Or.inl (Or.inr hdC)
      · rcases eq_or_ne d c with rfl | hNe
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hNe, hdA⟩
  have hxOut : x ∈ P \ (D ∪ U) := by
    rw [hDU]
    exact Finset.mem_sdiff.mpr ⟨hxP, fun hxUnion => (Finset.mem_union.mp hxUnion).elim hxNoC hxNoA⟩
  have hxMin (q : ℕ) (hq : q ∈ P \ (D ∪ U)) : x ≤ q := by
    rw [hDU] at hq
    obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
    by_cases hqSmall : q ≤ 10 ^ 45
    · have hqS : q ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hqP, fun hqC => hqOut (Finset.mem_union_left _ hqC)⟩, hqSmall⟩
      have hqRest : q ∈ S \ A :=
        Finset.mem_sdiff.mpr ⟨hqS, fun hqA => hqOut (Finset.mem_union_right _ hqA)⟩
      exact hxMinRest q hqRest
    · exact hxLe.trans (Nat.lt_of_not_ge hqSmall).le
  have hU : U ⊆ P \ D := by
    intro d hd
    obtain ⟨hdNe, hdA⟩ := Finset.mem_erase.mp hd
    obtain ⟨hdP, hdNoC⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp (hAS hdA)).1
    exact Finset.mem_sdiff.mpr ⟨hdP, fun hdD => (Finset.mem_insert.mp hdD).elim hdNe hdNoC⟩
  obtain ⟨p, _, _, _, _, _, _, _, _, _, _, _, hpList, _, _, _, _,
    _, _, _, _, _, _, _, hpMin, _⟩ :=
    core45_near_sixth_exterior_cutoff_with_first_min h hS hm4 he4 hb hCore hc hcD hCount
  have hExteriorFloor (d : ℕ) (hd : d ∈ P \ D) : 58922351164924629223 ≤ d :=
    (near_first_candidate_floor (p := p) hb hc hpList).trans (hpMin d hd)
  have hUFloor (d : ℕ) (hd : d ∈ U) : 58922351164924629223 ≤ d := hExteriorFloor d (hU hd)
  have hxLo := hExteriorFloor x (Finset.mem_sdiff.mpr ⟨hxP, fun hd =>
    (Finset.mem_sdiff.mp hxOut).2 (Finset.mem_union_left _ hd)⟩)
  obtain ⟨hxPrime, hxNeTwo⟩ := hP x hxP
  have hxHi : x < 10 ^ 45 := by
    have hxOdd := Nat.odd_iff.mp (hxPrime.odd_of_ne_two hxNeTwo)
    have hEven : ((10 : ℕ) ^ 45) % 2 = 0 := by decide +kernel
    exact hxLe.lt_of_ne fun hxEq => Nat.one_ne_zero
      (hxOdd.symm.trans ((congrArg (fun k : ℕ => k % 2) hxEq).trans hEven))
  have hxDvdRaw := (Finset.mem_filter.mp hxQ).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hSeedEq : (2 : ℕ) ^ padicValNat 2 n + 1 = 2 ^ 5114 + 1 :=
    congrArg (fun k : ℕ => 2 ^ k + 1) hm
  have hxDvd : x ∣ (2 : ℕ) ^ 5114 + 1 := hSeedEq ▸ hxDvdRaw
  have hxOrder : (4 * 2557 : ℕ) ∣ x - 1 :=
    four_mul_index_dvd_prime_sub_one_of_binary_seed (s := 2557) hxPrime
      ((by decide : 5 < 58922351164924629223).trans_le hxLo)
      prime_and_odd_2557.1 prime_and_odd_2557.2 hxDvd
  obtain ⟨_, hAvailable, hNoEleven, hCover, hCoreFloor⟩ := available_factors_data hb hc
  have hxShape := small_binary_successor_shape_for_cover hP E hm4 he4 hDP hAvailable hNoEleven hCover
    hCoreFloor hU hUFloor hxOut hxMin (Nat.succ_le_of_lt hxHi) ((show (4 : ℕ) ∣ 4 * 2557 from
      ⟨2557, rfl⟩).trans hxOrder)
  exact ⟨x, hxLo, hxHi, hxDvd, hxOrder, hxShape⟩

#print axioms core45_near_first_small_binary_source_cases

end OMA.Erdos1052Z11NearFirstSmallBinarySources
