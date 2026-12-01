import Erdos1052Z11SingleLargeNonseedAt2362AtTwenty
import Erdos1052Z11ExcludeSingleLargeNonseedAt2362
import Erdos1052Z11NearSingleLargeNonseedEarlyEleven
import Erdos1052Z11FarNineSmallPrefixWeight
import Erdos1052Z11FarPrefixSeedsThrough1294
import Erdos1052Z11ElevenPrefixAt2362
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleNonseedSeedCountsAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty (core45_single_large_nonseed_at_2362_at_twenty)
open OMA.Erdos1052Z11ExcludeSingleLargeNonseedAt2362 (core45_no_large_nonseed_terminal_at_2362)
open OMA.Erdos1052Z11NearSingleLargeNonseedEarlyEleven (core45_near_six_large_small_weight_bounds)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight
  (core45_far_six_large_small_binary_weight_le_1278 core45_small_subset_binary_weight_le)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11FarPrefixSeedsThrough1294 (far_prefix_prime_not_dvd_binary_through_1294)
open OMA.Erdos1052Z11ElevenPrefixAt2362
  (far_prefix_prime_not_dvd_eleven_at_2362 near_prefix_prime_not_dvd_eleven_at_2362)
open OMA.Erdos1052Z11NearPrefixSeedsThrough1294 (near_prefix_prime_not_dvd_binary_through_1294)
open private near_eight_small_exterior_catalog from Erdos1052Z11NearBinaryIndexAt1138
open OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight (core45_small_binary_seed_prime_of_early_halves)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private small_card_le_fourteen from Erdos1052Z11SixLargeAtTwentyExponents

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6400

private theorem checked_halves_at_2362 :
    nearEighteenBinaryHalfIndices.filter (fun i => decide (2657 ≤ i ∧ i ≤ 2911)) =
      [2657, 2659, 2897] := by decide +kernel

/-- The remaining binary exponent is 5314 or 5318 in either profile. -/
theorem core45_single_large_nonseed_binary_halves_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → m / 2 = 2657 ∨ m / 2 = 2659 := by
  intro P T G m e N hCount hG hOne
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let s := m / 2
  obtain ⟨r, hrEq, hrW, _⟩ := core45_single_large_nonseed_at_2362_at_twenty
    h hS hm4 he4 hb hCore he hCount hG hOne
  change w r ≤ 4086 at hrW
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  change N = {r} at hrEq
  rw [hG, hOne, hrEq, Finset.sum_singleton] at hVal
  have hsLo : 2657 ≤ s := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hsEq : s = m / 2 := rfl
  have hCases (hW : (∑ p ∈ S, w p) ≤ 1353) : s ∈ [2657, 2659, 2897] := by
    have hsHi : s ≤ 2911 := by omega
    have hsMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
      (show m ≤ 109630 by omega)).1
    have hFilter : s ∈ nearEighteenBinaryHalfIndices.filter (fun i => decide (2657 ≤ i ∧ i ≤ 2911)) :=
      List.mem_filter.mpr ⟨hsMem, decide_eq_true ⟨hsLo, hsHi⟩⟩
    rwa [checked_halves_at_2362] at hFilter
  have hHalves (hW : (∑ p ∈ S, w p) ≤ 1278) : s = 2657 ∨ s = 2659 := by
    have hs := hCases (hW.trans (by decide : 1278 ≤ 1353))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    omega
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨hW, hRefine⟩ := core45_near_six_large_small_weight_bounds
      h hS hm4 he4 hb hCore hc hcD hCount hG
    have hTable : s ∈ binaryHalvesThrough1294 :=
      of_decide_eq_true (List.all_eq_true.mp
        (by decide +kernel : ([2657,2659,2897] : List ℕ).all (fun i => decide (i ∈ binaryHalvesThrough1294)) = true)
        s (hCases hW))
    exact hHalves ((hRefine hTable).trans (by decide : 1228 ≤ 1278))
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    exact hHalves (core45_far_six_large_small_binary_weight_le_1278
      h hS hm4 he4 hb hCore hAbsent hCount hG)

/-- There are at most three small seed divisors, of which at most two divide
the eleven seed. A distant profile has room for one fewer in each count. -/
theorem core45_single_large_nonseed_small_seed_counts_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      K.card ≤ 3 ∧ (S.filter (fun p => p ∣ Y)).card + 1 ≤ K.card ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → K.card ≤ 2) := by
  intro P T G S m e N X Y K hCount hG hOne
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let s := m / 2
  have hs := core45_single_large_nonseed_binary_halves_at_2362 h hS hm4 he4 hb hCore he hCount hG hOne
  have hsEq : s = m / 2 := rfl
  have hsLo : 2657 ≤ s := by rcases hs with hi | hi <;> omega
  change m % 4 = 2 at hm4
  have hmEq : 2 * s = m := by omega
  have hsTable : s ∈ binaryHalvesThrough1294 := by
    change s = 2657 ∨ s = 2659 at hs
    rcases hs with hi | hi <;> rw [hi] <;> decide +kernel
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hKS : K ⊆ S := Finset.filter_subset _ _
  obtain ⟨U, hUS, hDisj, hProfile, hFar⟩ : ∃ U ⊆ S, Disjoint U K ∧
      ((U.card = 8 ∧ (∑ p ∈ U, w p) ≤ 569) ∨ (U.card = 9 ∧ (∑ p ∈ U, w p) ≤ 567)) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → U.card = 9 ∧ (∑ p ∈ U, w p) ≤ 567) := by
    have avoid {U : Finset ℕ} (hNoX : ∀ p ∈ U, ¬ p ∣ X)
        (hNoY : ∀ p ∈ U, ¬ p ∣ (1 + 11 ^ (2362 : ℕ)) / 122) : Disjoint U K := by
      refine Finset.disjoint_left.mpr fun p hpU hpK => ?_
      rcases (Finset.mem_filter.mp hpK).2 with hX | hY
      · exact hNoX p hpU hX
      · apply hNoY p hpU
        change p ∣ (1 + 11 ^ n.factorization 11) / 122 at hY
        rwa [he] at hY
    by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hNear
      obtain ⟨U, hUS, hUCard, hCatalog, hUW⟩ := near_eight_small_exterior_catalog
        h hS hm4 he4 hb hCore hc hcD hCount hG
      refine ⟨U, hUS, avoid ?_ (fun p hp => near_prefix_prime_not_dvd_eleven_at_2362 (hCatalog p hp)),
        Or.inl ⟨hUCard, hUW⟩, fun hAbsent => (hAbsent c hc hcD).elim⟩
      intro p hp
      have hNo := near_prefix_prime_not_dvd_binary_through_1294 (hCatalog p hp) hsTable
        (hP p (hSP (hUS hp))).1
      rwa [hmEq] at hNo
    · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
      obtain ⟨U, hUS, hUCard, hUW, hCatalog⟩ := core45_far_nine_small_prefix_weight
        h hS hm4 he4 hb hCore hAbsent
      refine ⟨U, hUS, avoid ?_ (fun p hp => far_prefix_prime_not_dvd_eleven_at_2362 (hCatalog p hp)),
        Or.inr ⟨hUCard, hUW⟩, fun _ => ⟨hUCard, hUW⟩⟩
      intro p hp
      have hNo := far_prefix_prime_not_dvd_binary_through_1294 (hCatalog p hp) hsTable
        (hP p (hSP (hUS hp))).1
      rwa [hmEq] at hNo
  have hKW : ∑ p ∈ K, w p = K.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simp
    intro p hpK
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP (hKS hpK))
    rcases (Finset.mem_filter.mp hpK).2 with hX | hY
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        (hX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    · have h122 : 122 ∣ 1 + 11 ^ e := by change 122 ∣ 1 + 11 ^ n.factorization 11; rw [he]; decide +kernel
      have hRaw : p ∣ 1 + 11 ^ e := hY.trans (Nat.div_dvd_of_dvd h122)
      rw [Nat.add_comm 1] at hRaw
      exact binary_weight_of_even_seed hpPrime hpTwo (by change n.factorization 11 % 2 = 0; omega) hRaw
  have hBudget {u M : ℕ} (hUCard : U.card = u) (hUW : (∑ p ∈ U, w p) ≤ M) :
      (∑ p ∈ S, w p) ≤ M + K.card + 126 * (14 - (u + K.card)) + 28 := by
    let V := U ∪ K
    have hVS : V ⊆ S := Finset.union_subset hUS hKS
    have hVC : V.card = u + K.card := by
      rw [show V = U ∪ K from rfl, Finset.card_union_of_disjoint hDisj, hUCard]
    have hVW : (∑ p ∈ V, w p) ≤ M + K.card := by
      rw [show V = U ∪ K from rfl, Finset.sum_union hDisj, hKW]
      exact Nat.add_le_add_right hUW _
    have hRest := core45_small_subset_binary_weight_le (U := S \ V) h hS hm4 he4 hb hCore
      (show S \ V ⊆ S from Finset.sdiff_subset)
    change (∑ p ∈ S \ V, w p) ≤ 126 * (S \ V).card + 28 at hRest
    rw [Finset.card_sdiff_of_subset hVS, hVC] at hRest
    have hTotal := Finset.sum_sdiff (f := w) hVS
    have hSCard : S.card ≤ 14 := small_card_le_fourteen hCount hG
    have hSubCard := Finset.card_le_card hVS
    omega
  have hImpossible (hW : (∑ p ∈ S, w p) ≤ 853) : False := by
    obtain ⟨r, hrEq, hrW, y, _, hry, hrDvd, hyY⟩ := core45_single_large_nonseed_at_2362_at_twenty
      h hS hm4 he4 hb hCore he hCount hG hOne
    have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
    change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
    change N = {r} at hrEq
    rw [hG, hOne, hrEq, Finset.sum_singleton] at hVal
    change w r ≤ 4086 at hrW
    have hrN : r ∈ N := hrEq.symm ▸ Finset.mem_singleton_self r
    have hrT : r ∈ T := Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hrN)
    exact core45_no_large_nonseed_terminal_at_2362 h hS hm4 he4 hb hCore he hrT
      ⟨show 4054 ≤ w r by omega, hrW⟩ hry hrDvd hyY
  have hPrefixAndSeeds : U.card + K.card ≤ 14 := by
    have hCard := Finset.card_le_card (Finset.union_subset hUS hKS)
    rw [Finset.card_union_of_disjoint hDisj] at hCard
    exact hCard.trans (small_card_le_fourteen hCount hG)
  have hKCard : K.card ≤ 3 := by
    by_contra! hTooMany
    apply hImpossible
    rcases hProfile with ⟨hUCard, hUW⟩ | ⟨hUCard, hUW⟩
    all_goals have hUpper := hBudget hUCard hUW; omega
  have hKFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : K.card ≤ 2 := by
    by_contra! hTooMany
    obtain ⟨hUCard, hUW⟩ := hFar hAbsent
    have hUpper := hBudget hUCard hUW
    apply hImpossible
    omega
  obtain ⟨x, hxS, hxX⟩ := core45_small_binary_seed_prime_of_early_halves h hS hm4 he4 hb hCore
    hCount hG hsTable
  have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxS, Or.inl hxX⟩
  have hxNotY : ¬ x ∣ Y := by
    intro hxY
    have hCop := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    change Nat.Coprime X Y at hCop
    have hDvd := Nat.dvd_gcd hxX hxY
    rw [hCop.gcd_eq_one] at hDvd
    exact (hP x (hSP hxS)).1.ne_one (Nat.dvd_one.mp hDvd)
  let A := S.filter (fun p => p ∣ Y)
  have hAS : A ⊆ K := fun p hp =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, Or.inr (Finset.mem_filter.mp hp).2⟩
  have hInsert := Finset.card_le_card (Finset.insert_subset hxK hAS)
  have hxA : x ∉ A := fun hp => hxNotY (Finset.mem_filter.mp hp).2
  rw [Finset.card_insert_of_notMem hxA] at hInsert
  exact ⟨hKCard, by omega, hKFar⟩

#print axioms core45_single_large_nonseed_binary_halves_at_2362
#print axioms core45_single_large_nonseed_small_seed_counts_at_2362

end OMA.Erdos1052Z11SingleNonseedSeedCountsAt2362
