import Erdos1052Z11Core45NearShortElevenTwelvePairs
import Erdos1052Z11NearSixLargeShortSeedPacking
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45NearShortElevenTenPairs

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45NearShortElevenTwelvePairs
  (nearShortElevenTwelvePairs core45_near_short_eleven_twelve_pairs)
open OMA.Erdos1052Z11NearSixLargeShortSeedPacking
  (core45_near_six_large_short_eleven_eighth_and_seed_packing)
open OMA.Erdos1052Z11Core45SixLargeShortElevenCases (core45_six_large_short_eleven_cases)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11SixLargeEarlySmallBinarySupport (core45_six_large_early_small_binary_support)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_at_838_842_898_914)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45ShortElevenCompleteLinks (core45_six_large_short_eleven_complete_links)
open OMA.Erdos1052Z11Core45SophieCofactorLinkCutoff (core45_short_eleven_binary_link_weight_le)
open OMA.Erdos1052Z11Core45ShortElevenCofactor (core45_short_eleven_seed_cofactor)
open OMA.Erdos1052Z11LowElevenSuccessorWeight
  (shortElevenSmallFactorSuccessorWeightCutoff short_eleven_successor_weight_impossible_of_small_factor)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases (core45_six_large_three_nonseed_exterior_weight)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private weight_le_of_disjoint_prefix from Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open private small_card_le_fourteen from Erdos1052Z11SixLargeAtTwentyExponents

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1024

private theorem binary_index_of_twelve_pairs {e s : ℕ} (hPair : (e, s) ∈ nearShortElevenTwelvePairs) :
    s ∈ ({2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) ∧ s ≠ 3041 :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : nearShortElevenTwelvePairs.all
    (fun row => decide (row.2 ∈ ({2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) ∧
      row.2 ≠ 3041)) = true) (e, s) hPair)

/-- Both composite Sophie blocks and the eleven seed require different small exterior primes. -/
theorem core45_near_short_eleven_small_seed_count_ge_three {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → e < 1138 → 3 ≤ K.card := by
  intro P T S G m e X Y K hCount hG heHi
  let U := S.filter (fun p => p ∣ Y)
  let V := S.filter (fun p => p ∣ X)
  obtain ⟨hB, hE, _, heCases⟩ := core45_six_large_short_eleven_cases h hS hm4 he4 hb hCore hCount hG heHi
  obtain ⟨hsMem, hsNe⟩ := binary_index_of_twelve_pairs
    (core45_near_short_eleven_twelve_pairs h hS hm4 he4 hb hCore hc hcD hCount hG heHi)
  have hUCard : 1 ≤ U.card := Finset.card_pos.mpr
    (core45_eleven_small_factor_of_single_large_at_838_842_898_914 h hS hm4 he4 hb hCore hE heCases)
  have hVCard : 2 ≤ V.card :=
    (core45_six_large_early_small_binary_support h hS hm4 he4 hb hCore hCount hG hB hsMem).2 hsNe
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hVS : V ⊆ S := Finset.filter_subset _ _
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun p hpU hpV => by
    have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    have hDvd := Nat.dvd_gcd (Finset.mem_filter.mp hpV).2 (Finset.mem_filter.mp hpU).2
    rw [hCoprime.gcd_eq_one] at hDvd
    exact (hP p (hSP (hUS hpU))).1.ne_one (Nat.dvd_one.mp hDvd)
  have hCover : U ∪ V ⊆ K := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpU | hpV
    · exact Finset.mem_filter.mpr ⟨hUS hpU, Or.inr (Finset.mem_filter.mp hpU).2⟩
    · exact Finset.mem_filter.mpr ⟨hVS hpV, Or.inl (Finset.mem_filter.mp hpV).2⟩
  have hCard := Finset.card_le_card hCover
  rw [Finset.card_union_of_disjoint hUV] at hCard
  omega

/-- The eight small prefix primes, three small seed primes, and at most three
other small exteriors contribute total binary successor weight at most 1030. -/
theorem core45_near_short_eleven_small_weight_le_1030 {n b c : ℕ}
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
    T.card ≤ 20 → G.card = 6 → e < 1138 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1030 := by
  intro P T S G e hCount hG heHi
  let m := padicValNat 2 n
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hKCard : 3 ≤ K.card :=
    core45_near_short_eleven_small_seed_count_ge_three h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  obtain ⟨A, hAS, hACard, _, _, _, hAvoid, hAWeight, _⟩ :=
    core45_near_six_large_short_eleven_eighth_and_seed_packing h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hSep : Disjoint A K := Finset.disjoint_left.mpr fun p hpA hpK =>
    (Finset.mem_filter.mp hpK).2.elim (hAvoid p hpA).1 (hAvoid p hpA).2
  have h122 : 122 ∣ 11 ^ e + 1 :=
    (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hSeedWeight (p : ℕ) (hp : p ∈ K) : w p = 1 := by
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP (hKS hp))
    rcases (Finset.mem_filter.mp hp).2 with hpX | hpY
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        (hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    · have hYDvd : Y ∣ 11 ^ e + 1 := by
        simpa only [Y, Nat.add_comm 1] using Nat.div_dvd_of_dvd h122
      exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (hpY.trans hYDvd)
  have hSmall (p : ℕ) (hp : p ∈ S) : w p ≤ 150 :=
    binary_weight_le_of_bound (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2) (by decide +kernel)
  have hBudget := weight_le_of_disjoint_prefix hAS hKS hSep
    (small_card_le_fourteen hCount hG) hAWeight hSeedWeight hSmall
  rw [hACard] at hBudget
  change (∑ p ∈ S, w p) + 149 * K.card ≤ 1477 at hBudget
  change (∑ p ∈ S, w p) ≤ 1030
  omega

/-- The close exponent pairs after the eight-prime weight bound. -/
def nearShortElevenTenPairs : List (ℕ × ℕ) :=
  [(838,2657),(838,2659),(842,2657),(842,2659),
   (898,2657),(898,2659),(898,2897),(914,2657),(914,2659),(914,2897)]

theorem near_short_eleven_ten_pairs_length : nearShortElevenTenPairs.length = 10 := by decide

private theorem checked_ten_pairs :
    nearShortElevenTwelvePairs.filter (fun row =>
      decide (row.2 ≤ 1380 + shortElevenSmallFactorSuccessorWeightCutoff row.1)) =
      nearShortElevenTenPairs := by
  decide +kernel

/-- The three direct links bound the binary half-index in terms of the small
successor weight and the eleven successor cutoff. -/
theorem core45_short_eleven_half_le_of_small_weight {n b M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let s := padicValNat 2 n / 2
    T.card ≤ 20 → G.card = 6 → e < 1138 → s ≠ 3041 →
      (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ M →
      s ≤ M + 350 + shortElevenSmallFactorSuccessorWeightCutoff e := by
  intro P T S G e s hCount hG heHi hsNe hW
  let m := padicValNat 2 n
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let C := shortElevenSmallFactorSuccessorWeightCutoff e
  change (∑ p ∈ S, w p) ≤ M at hW
  obtain ⟨_, hE, hN, heCases⟩ := core45_six_large_short_eleven_cases h hS hm4 he4 hb hCore hCount hG heHi
  obtain ⟨y, hy, r, _, p, hp, q, hq, a, ha, z, hz, _, hTriple, _, hrDvd, hpDvd, hqDvd, _⟩ :=
    core45_six_large_short_eleven_complete_links h hS hm4 he4 hb hCore hCount hG heHi
  change N.card = 3 at hN
  change N = {r, p, q} at hTriple
  have hpq : p ≠ q := by
    rintro rfl
    have hSing : ({p, p} : Finset ℕ) = {p} := by ext x; simp
    rw [hTriple, hSing] at hN
    have hLe := Finset.card_insert_le r ({p} : Finset ℕ)
    rw [Finset.card_singleton] at hLe
    omega
  have hrFresh : r ∉ ({p, q} : Finset ℕ) := by
    intro hrMem
    rw [hTriple, Finset.insert_eq_of_mem hrMem, Finset.card_pair hpq] at hN
    omega
  have hLink := core45_short_eleven_binary_link_weight_le h hS hm4 he4 hb hCore hCount hG heHi hsNe
  have hpW : w p ≤ m / 4 - 15 := hLink a ha p (Finset.mem_of_mem_filter _ hp) hpDvd
  have hqW : w q ≤ m / 4 - 15 := hLink z hz q (Finset.mem_of_mem_filter _ hq) hqDvd
  obtain ⟨d, hd, hdEq, _⟩ := core45_short_eleven_seed_cofactor h hS hm4 he4 hb hCore hE heCases y hy
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hy
  have hyPos : 1 ≤ y := (by decide : (1 : ℕ) ≤ 10 ^ 45).trans (Finset.mem_filter.mp hyG).2.le
  have hrW : w r < C := by
    by_contra! hLarge
    exact short_eleven_successor_weight_impossible_of_small_factor heCases hd hyPos
      hdEq hrDvd ((pow_dvd_pow 2 hLarge).trans pow_padicValNat_dvd)
  have hSplit := core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  change m = (∑ x ∈ S, w x) + (∑ x ∈ N, w x) + 382 at hSplit
  rw [hTriple, Finset.sum_insert hrFresh, Finset.sum_pair hpq] at hSplit
  change m % 4 = 2 at hm4
  have hHalf : s = m / 2 := rfl
  have hsLo : 2657 ≤ s := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hQuarter : 15 ≤ m / 4 := by
    omega
  change s ≤ M + 350 + C
  omega

/-- The eight-prime small weight bound leaves ten pairs in the short eleven window. -/
theorem core45_near_short_eleven_ten_pairs {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let s := padicValNat 2 n / 2
    T.card ≤ 20 → G.card = 6 → e < 1138 → (e, s) ∈ nearShortElevenTenPairs := by
  intro P T G e s hCount hG heHi
  have hGrid := core45_near_short_eleven_twelve_pairs h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  have hsNe := (binary_index_of_twelve_pairs hGrid).2
  have hW := core45_near_short_eleven_small_weight_le_1030 h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  have hCut : s ≤ 1380 + shortElevenSmallFactorSuccessorWeightCutoff e :=
    core45_short_eleven_half_le_of_small_weight (M := 1030) h hS hm4 he4 hb hCore hCount hG heHi hsNe hW
  rw [← checked_ten_pairs]
  exact List.mem_filter.mpr ⟨hGrid, decide_eq_true hCut⟩

#print axioms core45_near_short_eleven_small_seed_count_ge_three
#print axioms core45_near_short_eleven_small_weight_le_1030
#print axioms near_short_eleven_ten_pairs_length
#print axioms core45_short_eleven_half_le_of_small_weight
#print axioms core45_near_short_eleven_ten_pairs

end OMA.Erdos1052Z11Core45NearShortElevenTenPairs
