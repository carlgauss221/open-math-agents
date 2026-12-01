import Erdos1052Z11BinaryWeightAt1138
import Erdos1052Z11NearSixLargeEightSmallWeight
import Erdos1052Z11NearSixLargeEighthSeedSupport
import Erdos1052Z11NearPrefixRankWeightBounds
import Erdos1052Z11SixLargeEarlySmallBinarySupport
import Erdos1052Z11NearPrefixSeedsThrough1294
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Erdos1052Z11BinaryHalf3041Obstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearBinaryIndexAt1138

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11BinaryWeightAt1138 (core45_binary_half_caps_at_1138_of_small_weight)
open OMA.Erdos1052Z11Core45SixLargeMiddleElevenCases (core45_six_large_middle_eleven_cases)
open OMA.Erdos1052Z11NearSixLargeEightSmallWeight (core45_near_six_large_eight_small_weight_at_twenty)
open OMA.Erdos1052Z11NearSixLargeEighthSeedSupport
  (near_seven_catalogued_prime_mem_six near_eighth_candidate_mem_of_catalogued_minimum)
open OMA.Erdos1052Z11NearMinimumAfterCore45 (near_minimum_cases)
open OMA.Erdos1052Z11NearPrefixRankWeightBounds (near_seven_weight_le_91)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11NearSixCatalogData (nearSixPrimeList)
open OMA.Erdos1052Z11NearSevenCatalogData (near_six_prime_list_subset_seven)
open OMA.Erdos1052Z11NearEightCatalogData (near_seven_prime_list_subset_eight)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_eight_prime_list_subset_nine)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294
  (binary_sophie_composite_blocks_through_1294 eleven_seed_composite_through_1294)
open OMA.Erdos1052Z11NearPrefixSeedsThrough1294
  (near_prefix_prime_not_dvd_binary_through_1294 near_prefix_prime_not_dvd_eleven_through_1294)
open OMA.Erdos1052Z11Core45SixLargeSmallBinaryProduct (core45_six_large_at_twenty_small_binary_product)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_of_not_prime)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private weight_le_of_disjoint_prefix from Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open private small_card_le_fourteen from Erdos1052Z11SixLargeAtTwentyExponents
open private small_support_card_of_two_large_blocks from Erdos1052Z11SixLargeEarlySmallBinarySupport

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

/-- With six large exteriors, eight small exteriors including the close prime
lie below the seventh cutoff and have total binary successor weight at most 569. -/
theorem near_eight_small_exterior_catalog_with_close_and_cut {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → ∃ U ⊆ S, U.card = 8 ∧ c ∈ U ∧
        (∀ p ∈ U, p < 1191 * 10 ^ 27) ∧
        (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) ∧
        (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 569 := by
  intro P T S G hCount hG
  let C := coreWith2179742219647188991 b
  obtain ⟨A, hAS, hACard, hcA, hAHi, hWeight, hForm, v, hv, hvHi, hvMin, _⟩ :=
    core45_near_six_large_eight_small_weight_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hAT : A ⊆ T := hAS.trans hST
  have hAP : A ⊆ P := hAT.trans Finset.sdiff_subset
  let V := A.erase c
  obtain ⟨hvS, hvNotA⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hvP, hvC⟩ := Finset.mem_sdiff.mp (hST hvS)
  have hCatA (p : ℕ) (hp : p ∈ A) : p = c ∨ p ∈ nearSixPrimeList :=
    near_seven_catalogued_prime_mem_six hb hc (hP p (hAP hp)).1 (hAHi p hp) (hForm p hp)
  have hCatV (p : ℕ) (hp : p ∈ V) : p ∈ nearSixPrimeList :=
    (hCatA p (Finset.mem_of_mem_erase hp)).resolve_left (Finset.ne_of_mem_erase hp)
  have hD : insert c C ⊆ P := Finset.insert_subset (hAP hcA) hCP
  have hV : V ⊆ P \ insert c C := by
    intro p hp
    obtain ⟨hpNe, hpA⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hAT hpA)
    exact Finset.mem_sdiff.mpr ⟨hpP, fun h => (Finset.mem_insert.mp h).elim hpNe hpC⟩
  have hJoin : insert c C ∪ V = C ∪ A := by
    rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hcA]
  have hvD : v ∈ P \ insert c C :=
    Finset.mem_sdiff.mpr ⟨hvP, fun h =>
      (Finset.mem_insert.mp h).elim (fun e => hvNotA (e.symm ▸ hcA)) hvC⟩
  obtain ⟨p, _, _, hpMem, hpMin⟩ := near_minimum_cases h hS hm4 he4 hb hCore hc hcD
  have hvLo := (near_first_candidate_floor hb hc hpMem).trans (hpMin v hvD)
  have hvNext : v ∈ P \ (insert c C ∪ V) := by
    rw [hJoin]
    exact Finset.mem_sdiff.mpr ⟨hvP, fun h => (Finset.mem_union.mp h).elim hvC hvNotA⟩
  have hvLeast (p : ℕ) (hp : p ∈ P \ (insert c C ∪ V)) : v ≤ p := by
    rw [hJoin] at hp
    obtain ⟨hpP, hpCA⟩ := Finset.mem_sdiff.mp hp
    exact hvMin p (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hpP, fun hpC => hpCA (Finset.mem_union_left _ hpC)⟩,
        fun hpA => hpCA (Finset.mem_union_right _ hpA)⟩)
  have hvCat := near_eighth_candidate_mem_of_catalogued_minimum
    hP hBalance hm4 he4 hb hc hD hV hCatV hvNext hvLeast hvLo hvHi
  have hvWeight := near_seven_weight_le_91 hvCat
  refine ⟨insert v A, Finset.insert_subset hvS hAS, ?_, Finset.mem_insert_of_mem hcA, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hvNotA, hACard]
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpA
    · exact hvHi
    · exact (hAHi p hpA).trans (by decide +kernel)
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpA
    · exact Or.inr (near_eight_prime_list_subset_nine p (near_seven_prime_list_subset_eight p hvCat))
    · rcases hCatA p hpA with rfl | hpSix
      · exact Or.inl hc
      · exact Or.inr (near_eight_prime_list_subset_nine p
          (near_seven_prime_list_subset_eight p (near_six_prime_list_subset_seven p hpSix)))
  · rw [Finset.sum_insert hvNotA]
    omega

private theorem near_eight_small_exterior_catalog {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → ∃ U ⊆ S, U.card = 8 ∧
        (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) ∧
        (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 569 := by
  intro P T S G hCount hG
  obtain ⟨U, hUS, hCard, _, _, hCatalog, hWeight⟩ :=
    near_eight_small_exterior_catalog_with_close_and_cut h hS hm4 he4 hb hCore hc hcD hCount hG
  exact ⟨U, hUS, hCard, hCatalog, hWeight⟩

private theorem binary_half_mem_prior_catalog {s : ℕ} (hs : s ∈ nearEighteenBinaryHalfIndices)
    (hHi : s ≤ 3829) (hNe : s ≠ 3041) : s ∈ binaryHalvesThrough1294 := by
  let R := nearEighteenBinaryHalfIndices.filter (fun t => decide (t ≤ 3829 ∧ t ≠ 3041))
  have hR : s ∈ R := List.mem_filter.mpr ⟨hs, decide_eq_true ⟨hHi, hNe⟩⟩
  have hChecked : R.all (fun t => decide (t ∈ binaryHalvesThrough1294)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hChecked s hR)

/-- At exponent 1138 the first eight small exteriors avoid both seeds.
The two composite binary blocks and the eleven seed contribute at least
three other small primes of binary weight one. -/
theorem core45_near_six_large_small_weight_le_1019_at_1138 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → e = 1138 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1019 := by
  intro P T S G e hCount hG he
  let m := padicValNat 2 n
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let U := S.filter (fun p => p ∣ Y)
  let V := S.filter (fun p => p ∣ X)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨A, hAS, hACard, hCatalog, hWeight⟩ :=
    near_eight_small_exterior_catalog h hS hm4 he4 hb hCore hc hcD hCount hG
  have hSCard : S.card ≤ 14 := small_card_le_fourteen hCount hG
  have hSmall (p : ℕ) (hp : p ∈ S) : w p ≤ 149 :=
    binary_weight_le_of_bound (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2) (by decide +kernel)
  have hBase : (∑ p ∈ S, w p) ≤ 1477 := by
    have hc := weight_le_of_disjoint_prefix (U := ∅) hAS (Finset.empty_subset _) (by simp)
      hSCard (hWeight.trans (by decide : 569 ≤ 577)) (by simp)
      (fun p hp => (hSmall p hp).trans (by decide : 149 ≤ 150))
    rw [hACard] at hc
    simpa only [Finset.card_empty, Nat.mul_zero, Nat.add_zero] using hc
  have hsHi : m / 2 ≤ 3829 :=
    (core45_binary_half_caps_at_1138_of_small_weight h hS hm4 he4 hb hCore hCount hG he hBase).1
  have hsMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
    (by change m ≤ 109630; omega)).1
  have hs := binary_half_mem_prior_catalog hsMem hsHi (core45_binary_half_ne_3041 h hS hm4 he4 hb hCore)
  obtain ⟨hB, hE, _, _⟩ := core45_six_large_middle_eleven_cases h hS hm4 he4 hb hCore hCount hG
    (show 1138 ≤ e by omega) (show e < 1198 by omega)
  change (G.filter (fun p => p ∣ X)).card = 2 at hB
  change (G.filter (fun p => p ∣ Y)).card = 1 at hE
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans hTP
  have hmEq : 2 * (m / 2) = m := by omega
  obtain ⟨a, d, hProd, ha, hd, haComp, hdComp⟩ := binary_sophie_composite_blocks_through_1294 hs
  change a * d = (2 ^ (2 * (m / 2)) + 1) / 5 at hProd
  rw [hmEq] at hProd
  have hAD : a * d = X := hProd
  have hSeeds := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hXDvd : X ∣ ∏ p ∈ T, p := (dvd_mul_right X Y).trans hSeeds.1
  have hVProd : (∏ p ∈ V, p) ≤ 10 ^ 360 :=
    (core45_six_large_at_twenty_small_binary_product h hS hm4 he4 hb hCore hCount hG).1
  have hVSmall : (∏ p ∈ V, p) < 10 ^ 361 := hVProd.trans_lt (by decide +kernel)
  have hCounts := small_support_card_of_two_large_blocks (L := 10 ^ 45)
    (fun p hp => (hP p (hTP hp)).1) (hAD.symm ▸ hXDvd) (hAD.symm ▸ hB)
    (hAD.symm ▸ hVSmall.trans ha) (hAD.symm ▸ hVSmall.trans hd) haComp
  rw [hAD] at hCounts
  have hVCard : 2 ≤ V.card := hCounts.2 hdComp
  have hYComp : ¬ Y.Prime := (eleven_seed_composite_through_1294 (Or.inl he)).2
  have hUCard : 1 ≤ U.card := Finset.card_pos.mpr
    (core45_eleven_small_factor_of_single_large_of_not_prime h hS hm4 he4 hb hCore hE hYComp)
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hVS : V ⊆ S := Finset.filter_subset _ _
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun p hpU hpV => by
    have hpDvd := Nat.dvd_gcd (Finset.mem_filter.mp hpV).2 (Finset.mem_filter.mp hpU).2
    rw [hSeeds.2.gcd_eq_one] at hpDvd
    exact (hP p (hSP (hUS hpU))).1.ne_one (Nat.dvd_one.mp hpDvd)
  have hSep : Disjoint A (U ∪ V) := Finset.disjoint_left.mpr fun p hpA hp => by
    have hpPrime := (hP p (hSP (hAS hpA))).1
    rcases Finset.mem_union.mp hp with hpU | hpV
    · exact near_prefix_prime_not_dvd_eleven_through_1294 (hCatalog p hpA) (Or.inl he)
        (Finset.mem_filter.mp hpU).2
    · have hpNo := near_prefix_prime_not_dvd_binary_through_1294 (hCatalog p hpA) hs hpPrime
      rw [hmEq] at hpNo
      exact hpNo (Finset.mem_filter.mp hpV).2
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [he]; decide +kernel
  have hYDvd : Y ∣ 11 ^ e + 1 := by
    simpa only [Y, Nat.add_comm 1] using Nat.div_dvd_of_dvd h122
  have hSeedWeight (p : ℕ) (hp : p ∈ U ∪ V) : w p = 1 := by
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP (Finset.union_subset hUS hVS hp))
    rcases Finset.mem_union.mp hp with hpU | hpV
    · exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        ((Finset.mem_filter.mp hpU).2.trans hYDvd)
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        ((Finset.mem_filter.mp hpV).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hCover : A ∪ (U ∪ V) ⊆ S := Finset.union_subset hAS (Finset.union_subset hUS hVS)
  have hCard := Finset.card_sdiff_add_card_eq_card hCover
  rw [Finset.card_union_of_disjoint hSep, hACard, Finset.card_union_of_disjoint hUV] at hCard
  have hSeedTotal : (∑ p ∈ U ∪ V, w p) = (U ∪ V).card := calc
    _ = ∑ _p ∈ U ∪ V, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = _ := by simp
  have hRest : (∑ p ∈ S \ (A ∪ (U ∪ V)), w p) ≤ (S \ (A ∪ (U ∪ V))).card * 149 := calc
    _ ≤ ∑ _p ∈ S \ (A ∪ (U ∪ V)), (149 : ℕ) :=
      Finset.sum_le_sum fun p hp => hSmall p (Finset.mem_sdiff.mp hp).1
    _ = _ := by simp
  have hSum := Finset.sum_sdiff (f := w) hCover
  rw [Finset.sum_union hSep, hSeedTotal, Finset.card_union_of_disjoint hUV] at hSum
  change (∑ p ∈ S \ (A ∪ (U ∪ V)), w p) + ((∑ p ∈ A, w p) + (U.card + V.card)) =
    (∑ p ∈ S, w p) at hSum
  change (∑ p ∈ A, w p) ≤ 569 at hWeight
  change (∑ p ∈ S, w p) ≤ 1019
  omega

theorem core45_near_six_large_small_weight_le_1030_at_1138 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → e = 1138 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1030 := by
  intro P T S G e hCount hG he
  exact (core45_near_six_large_small_weight_le_1019_at_1138
    h hS hm4 he4 hb hCore hc hcD hCount hG he).trans (by decide)

/-- The remaining close-profile binary half-indices at eleven exponent 1138. -/
def nearBinaryHalvesAt1138 : List ℕ := [2657, 2659, 2897, 2971, 3011, 3083, 3217, 3251]

def nearBinaryHalvesWithElevenClusterAt1138 : List ℕ := [2657, 2659, 2897]

theorem near_binary_half_counts_at_1138 :
    nearBinaryHalvesAt1138.length = 8 ∧ nearBinaryHalvesWithElevenClusterAt1138.length = 3 := by decide

theorem core45_near_binary_half_mem_at_1138 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → n.factorization 11 = 1138 →
      padicValNat 2 n / 2 ∈ nearBinaryHalvesAt1138 := by
  intro P T G hCount hG he
  let m := padicValNat 2 n
  let s := m / 2
  have hW := core45_near_six_large_small_weight_le_1030_at_1138
    h hS hm4 he4 hb hCore hc hcD hCount hG he
  have hsHi : s ≤ 3382 :=
    (core45_binary_half_caps_at_1138_of_small_weight h hS hm4 he4 hb hCore hCount hG he hW).1
  have hs := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
    (by change m ≤ 109630; change m / 2 ≤ 3382 at hsHi; omega)).1
  have hsNe := core45_binary_half_ne_3041 h hS hm4 he4 hb hCore
  have hChecked : nearEighteenBinaryHalfIndices.filter (fun t => decide (t ≤ 3382 ∧ t ≠ 3041)) =
      nearBinaryHalvesAt1138 := by decide +kernel
  rw [← hChecked]
  exact List.mem_filter.mpr ⟨hs, decide_eq_true ⟨hsHi, hsNe⟩⟩

theorem core45_near_binary_exponent_le_6502_at_1138 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → n.factorization 11 = 1138 → padicValNat 2 n ≤ 6502 := by
  intro P T G hCount hG he
  have hs := core45_near_binary_half_mem_at_1138 h hS hm4 he4 hb hCore hc hcD hCount hG he
  have hHi : padicValNat 2 n / 2 ≤ 3251 := of_decide_eq_true
    (List.all_eq_true.mp (by decide : nearBinaryHalvesAt1138.all (fun s => decide (s ≤ 3251)) = true) _ hs)
  omega

/-- Two nonseeds in the eleven cluster restrict the close profiles to three binary half-indices. -/
theorem core45_near_binary_half_mem_of_eleven_cluster_at_1138 {n b c : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → e = 1138 → ∀ y ∈ E, ∀ r ∈ N, r ∣ y + 1 →
      ∀ q ∈ N, q ≠ r → (q ∣ y + 1 ∨ q ∣ r + 1) →
      m / 2 ∈ nearBinaryHalvesWithElevenClusterAt1138 := by
  intro P T G m e E N hCount hG he y hyE r hrN hrDvd q hqN hqr hLink
  have hW := core45_near_six_large_small_weight_le_1030_at_1138 h hS hm4 he4 hb hCore hc hcD hCount hG he
  have hCaps := (core45_binary_half_caps_at_1138_of_small_weight h hS hm4 he4 hb hCore hCount hG he hW).2
    y hyE r hrN hrDvd q hqN hqr hLink
  change 3 * (m / 2) + 1 ≤ 2 * (1030 + 3339) at hCaps
  have hHi : m / 2 ≤ 2912 := by omega
  have hs := core45_near_binary_half_mem_at_1138 h hS hm4 he4 hb hCore hc hcD hCount hG he
  have hChecked : nearBinaryHalvesAt1138.filter (fun s => decide (s ≤ 2912)) =
      nearBinaryHalvesWithElevenClusterAt1138 := by decide
  rw [← hChecked]
  exact List.mem_filter.mpr ⟨hs, decide_eq_true hHi⟩

#print axioms near_eight_small_exterior_catalog_with_close_and_cut
#print axioms core45_near_six_large_small_weight_le_1019_at_1138
#print axioms core45_near_six_large_small_weight_le_1030_at_1138
#print axioms near_binary_half_counts_at_1138
#print axioms core45_near_binary_half_mem_at_1138
#print axioms core45_near_binary_exponent_le_6502_at_1138
#print axioms core45_near_binary_half_mem_of_eleven_cluster_at_1138

end OMA.Erdos1052Z11NearBinaryIndexAt1138
