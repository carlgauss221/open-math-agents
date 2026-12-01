import Erdos1052Z11NearOnlyOneSmallSeedAt2446
import Erdos1052Z11NearOrderedSmallMinimaAtTwenty
import Erdos1052Z11NearTenPrefixWeight457
import Erdos1052Z11NearTenSeedExclusionAt2446
import Erdos1052Z11TerminalWeightThrough4165
import Erdos1052Z11SmallBinarySeedSuccessorsAtTwenty
import Erdos1052Z11ExcludeFarAt2446AtTwenty
import Erdos1052Z11ExcludeSingleLargeNonseedAtTwenty2362
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeNearAt2446AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearOnlyOneSmallSeedAt2446 (core45_near_only_one_small_seed_at_2446)
open OMA.Erdos1052Z11NearOrderedSmallMinimaAtTwenty (core45_near_ordered_small_minima_at_twenty)
open OMA.Erdos1052Z11NearTenPrefixWeight457 (core45_near_ten_small_prefix_weight_le_457)
open OMA.Erdos1052Z11NearTenSeedExclusionAt2446 (core45_near_prefix_insert_seed_free_at_2446)
open OMA.Erdos1052Z11NearNineCatalogData (near_nine_prime_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11TerminalWeightThrough4165 (core45_single_nonseed_weight_le_4163_at_2446)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SmallExteriorWeightAtThree (core45_small_subset_binary_weight_le_of_card_le_three)
open OMA.Erdos1052Z11SmallBinarySeedSuccessorsAtTwenty
  (core45_small_binary_seed_cannot_be_supplied_at_twenty)
open OMA.Erdos1052Z11ExcludeFarAt2446AtTwenty
  (core45_far_single_large_nonseed_eleven_ge_2458_at_twenty)
open OMA.Erdos1052Z11ExcludeSingleLargeNonseedAtTwenty2362
  (core45_single_large_nonseed_eleven_ge_2446_at_twenty)
open OMA.Erdos1052Z11SixLargeElevenWindowAtTwenty (core45_six_large_at_twenty_eleven_mem_sieve)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open private small_prime_lt_cut from Erdos1052Z11ExcludeSixLargeThrough1726

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

/-- With a close prime, at most twenty exteriors, exactly six large ones
and exactly one large nonseed exclude eleven exponent 2446. -/
theorem core45_near_eleven_exponent_ne_2446_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e ≠ 2446 := by
  intro P T G m e N hCount hG hOne he
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let W := ∑ p ∈ S, w p
  obtain ⟨_, hSCard, _, hXCard, _, _, _⟩ :=
    core45_near_only_one_small_seed_at_2446 h hS hm4 he4 hb hCore hc hcD he hCount hG hOne
  change S.card = 14 at hSCard
  change (S.filter (fun p => p ∣ X)).card = 1 at hXCard
  obtain ⟨_, _, _, _, hmW⟩ :=
    core45_single_nonseed_weight_le_4163_at_2446 h hS hm4 he4 hb hCore he hCount hG hOne
  change (m = 5314 ∧ 767 ≤ W) ∨ (m = 5318 ∧ 771 ≤ W) at hmW
  have hmCases := hmW.imp And.left And.left
  have hWLo : 767 ≤ W := by
    rcases hmW with ⟨_, hW⟩ | ⟨_, hW⟩ <;> omega
  have hmHalf : m / 2 = 2657 ∨ m / 2 = 2659 := by omega
  obtain ⟨A, hAS, hACard, hcA, hCatalog, z, hz, hMin, hWeight⟩ :=
    core45_near_ten_small_prefix_weight_le_457 h hS hm4 he4 hb hCore hc hcD hCount hG
  let U := insert z A
  change (∑ p ∈ U, w p) ≤ 457 at hWeight
  have hDisjoint : Disjoint U K := core45_near_prefix_insert_seed_free_at_2446
    h hS hm4 he4 hb hCore hc he hmHalf hAS hcA hCatalog hz hMin
  obtain ⟨hzS, hzA⟩ := Finset.mem_sdiff.mp hz
  have hUS : U ⊆ S := Finset.insert_subset hzS hAS
  have hUCard : U.card = 10 := by
    change (insert z A).card = 10
    rw [Finset.card_insert_of_notMem hzA, hACard]
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hzCap : z ≤ 5000001 * 10 ^ 31 := by
    obtain ⟨p₀, q₀, r₀, s₀, t₀, u₀, v₀, w₀, z₀, hOrder, hSub, _, _, _, _, _,
      _, _, _, _, _, _, hz₀Hi, _⟩ :=
      core45_near_ordered_small_minima_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
    let xs : List ℕ := [c, p₀, q₀, r₀, s₀, t₀, u₀, v₀, w₀, z₀]
    let V := xs.toFinset
    change xs.Pairwise (· < ·) at hOrder
    change V ⊆ S at hSub
    have hVCard : V.card = 10 := (List.toFinset_card_of_nodup (hOrder.imp ne_of_lt)).trans rfl
    have hEnd : xs = xs.take 9 ++ [z₀] := rfl
    have hPair : (xs.take 9 ++ [z₀]).Pairwise (· < ·) := hEnd ▸ hOrder
    have hVCap (p : ℕ) (hp : p ∈ V) : p ≤ z₀ := by
      have hMem : p ∈ xs := List.mem_toFinset.mp hp
      rw [hEnd] at hMem
      rcases List.mem_append.mp hMem with hpHead | hpEnd
      · exact ((List.pairwise_append.mp hPair).2.2 p hpHead z₀ (by simp)).le
      · exact (List.mem_singleton.mp hpEnd).le
    have hOutside : ∃ d ∈ V, d ∉ A := by
      by_contra! hNo
      have hCards := Finset.card_le_card (show V ⊆ A from hNo)
      omega
    obtain ⟨d, hdV, hdA⟩ := hOutside
    exact (hMin d (Finset.mem_sdiff.mpr ⟨hST (hSub hdV), hdA⟩)).trans
      ((hVCap d hdV).trans hz₀Hi.le)
  have hUCap (p : ℕ) (hp : p ∈ U) : p ≤ 5000001 * 10 ^ 31 := by
    rcases Finset.mem_insert.mp hp with hpz | hpA
    · exact hpz.symm ▸ hzCap
    rcases hCatalog p hpA with hpClose | hpNear
    · exact (by decide +kernel : ∀ q ∈ closePrimes, q ≤ (5000001 : ℕ) * 10 ^ 31) p hpClose
    · exact ((CoreTree.valid_spec near_nine_prime_tree_valid).2.2 p hpNear).2.le.trans
        (by decide +kernel)
  obtain ⟨x, hXSingleton⟩ := Finset.card_eq_one.mp hXCard
  have hxMem : x ∈ S.filter (fun p => p ∣ X) :=
    hXSingleton.symm ▸ Finset.mem_singleton_self x
  obtain ⟨hxS, hxX⟩ := Finset.mem_filter.mp hxMem
  have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxS, Or.inl hxX⟩
  have hxU : x ∉ U := fun hxu => Finset.disjoint_left.mp hDisjoint hxu hxK
  have hxT := hST hxS
  have hxE := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxT).1).1
  have hxPrime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hxE).2
  have hxTwo := (Finset.mem_erase.mp hxE).1
  have hxSmall : x ≤ 10 ^ 45 := (Finset.mem_filter.mp hxS).2
  change m % 4 = 2 at hm4
  have hxWeight : w x = 1 :=
    binary_weight_of_even_seed hxPrime hxTwo (by omega : m % 2 = 0)
      (hxX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  let R := S \ insert x U
  have hRS : R ⊆ S := Finset.sdiff_subset
  have hInsertSub : insert x U ⊆ S := Finset.insert_subset hxS hUS
  have hRCard : R.card = 3 := by
    change (S \ insert x U).card = 3
    rw [Finset.card_sdiff_of_subset hInsertSub, Finset.card_insert_of_notMem hxU, hSCard, hUCard]
  have hSum := Finset.sum_sdiff (f := w) hInsertSub
  rw [Finset.sum_insert hxU, hxWeight] at hSum
  change (∑ p ∈ R, w p) + (1 + ∑ p ∈ U, w p) = W at hSum
  have hRLo : 309 ≤ ∑ p ∈ R, w p := by omega
  have hTailWeight (p : ℕ) (hp : p ∈ R) : 34 ≤ w p := by
    have hCard : (R.erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, hRCard]
    have hSub : R.erase p ⊆ S := (Finset.erase_subset _ _).trans hRS
    have hUpper := (core45_small_subset_binary_weight_le_of_card_le_three h hS hm4 he4 hb hCore
      hSub (hCard.le.trans (by decide))).2 hCard.le
    change (∑ q ∈ R.erase p, w q) ≤ 126 * (R.erase p).card + 23 at hUpper
    rw [hCard] at hUpper
    have hErase := Finset.add_sum_erase R w hp
    omega
  have hSupport (p : ℕ) (hpT : p ∈ T) (hpDvd : p ∣ x + 1) : p ∈ U ∪ R := by
    by_cases hpU : p ∈ U
    · exact Finset.mem_union_left _ hpU
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpT,
      (Nat.le_of_dvd (Nat.succ_pos x) hpDvd).trans
        (Nat.succ_le_of_lt (small_prime_lt_cut hxPrime hxTwo hxSmall))⟩
    have hpX : p ≠ x := by
      intro hEq
      exact hxPrime.not_dvd_one ((Nat.dvd_add_right (dvd_refl x)).mp (hEq ▸ hpDvd))
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpS, fun hpIn =>
      (Finset.mem_insert.mp hpIn).elim hpX hpU⟩)
  exact core45_small_binary_seed_cannot_be_supplied_at_twenty
    h hS hm4 he4 hb hCore hxT hxSmall hxX hmCases hUCap hSupport hTailWeight

/-- With six large exteriors and one large nonseed among at most twenty
exteriors, the eleven exponent is at least 2458 in every profile. -/
theorem core45_single_large_nonseed_eleven_ge_2458_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 2458 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    have hOld : 2446 ≤ e := core45_single_large_nonseed_eleven_ge_2446_at_twenty
      h hS hm4 he4 hb hCore hCount hG hOne
    have hNe : e ≠ 2446 := core45_near_eleven_exponent_ne_2446_at_twenty
      h hS hm4 he4 hb hCore hc hcD hCount hG hOne
    change e % 4 = 2 at he4
    by_contra! hHi
    have hSieve := core45_six_large_at_twenty_eleven_mem_sieve h hS hm4 he4 hb hCore hCount hG
      (by omega : 838 ≤ e) (by omega : e < 2764)
    have hWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 1223 < t ∧ t < 1229) :=
      Finset.mem_filter.mpr ⟨hSieve, by omega⟩
    rw [show elevenSurvivors.filter (fun t => 1223 < t ∧ t < 1229) = ∅ by decide +kernel] at hWindow
    exact Finset.notMem_empty _ hWindow
  · exact core45_far_single_large_nonseed_eleven_ge_2458_at_twenty h hS hm4 he4 hb hCore
      (fun c hc hcD => hClose ⟨c, hc, hcD⟩) hCount hG hOne

#print axioms core45_near_eleven_exponent_ne_2446_at_twenty
#print axioms core45_single_large_nonseed_eleven_ge_2458_at_twenty

end OMA.Erdos1052Z11ExcludeNearAt2446AtTwenty
