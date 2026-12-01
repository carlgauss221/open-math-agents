import Erdos1052Z11Core45ShortSeedHeavySuccessor
import Erdos1052Z11Core45NearShortElevenTenPairs
import Erdos1052Z11NearSixLargeShortSeedPacking
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45NearShortElevenFourPairs

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45ShortSeedHeavySuccessor (core45_short_eleven_small_seed_successor_weight_lt_90)
open OMA.Erdos1052Z11Core45NearShortElevenTwelvePairs (core45_near_short_eleven_twelve_pairs)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearSixLargeShortSeedPacking (core45_near_six_large_short_eleven_eighth_and_seed_packing)
open OMA.Erdos1052Z11Core45NearShortElevenTenPairs
  (nearShortElevenTenPairs core45_near_short_eleven_ten_pairs core45_short_eleven_half_le_of_small_weight
    core45_near_short_eleven_small_seed_count_ge_three)
open OMA.Erdos1052Z11LowElevenSuccessorWeight (shortElevenSmallFactorSuccessorWeightCutoff)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1600

/-- A bound on each of the three saturated links bounds the total small
weight. The checked eight-prime prefix contributes at most 577. -/
theorem core45_near_short_eleven_small_weight_le_of_links {n b c L : ℕ}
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
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → e < 1138 →
      (∀ U ⊆ S, c ∈ U → (∀ p ∈ U, p < 1191 * 10 ^ 27) →
        (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) →
        K ⊆ S \ U → (S \ U).card = 2 * K.card →
        (∀ x ∈ K, ∃ r ∈ S \ U, r ∣ x + 1) →
        (∀ r ∈ (S \ U) \ K, ∃ x ∈ K, r ∣ x + 1) →
        ∀ r ∈ (S \ U) \ K, ∀ x ∈ K, r ∣ x + 1 → padicValNat 2 (r + 1) ≤ L) →
      (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 580 + 3 * L := by
  intro P T S G e m X Y K hCount hG heHi hLinks
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨U, hUS, _, hcU, hUHi, hUCatalog, hNoSeed, hWeight, hSupply, _, hKHi, hSaturation⟩ :=
    core45_near_six_large_short_eleven_eighth_and_seed_packing h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  have hKLo : 3 ≤ K.card := core45_near_short_eleven_small_seed_count_ge_three h hS hm4 he4 hb hCore hc hcD
    hCount hG heHi
  have hK : K.card = 3 := by change K.card ≤ 3 at hKHi; omega
  let R := S \ U
  obtain ⟨hRCard, hSource⟩ := hSaturation hKLo
  change R.card = 6 at hRCard
  change ∀ d ∈ R \ K, ∃ x ∈ K, d ∣ x + 1 at hSource
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hKR : K ⊆ R := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨hKS hp, fun hUp => ?_⟩
    exact ((Finset.mem_filter.mp hp).2).elim (hNoSeed p hUp).1 (hNoSeed p hUp).2
  have hSmall : (R \ K).card = 3 := by rw [Finset.card_sdiff_of_subset hKR, hRCard, hK]
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have h122 : 122 ∣ 1 + (11 : ℕ) ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hRawSeed (p : ℕ) (hp : p ∈ K) : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e :=
    (Finset.mem_filter.mp hp).2.imp
      (fun hd => hd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
      (fun hd => hd.trans (Nat.div_dvd_of_dvd h122))
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hKW : (∑ p ∈ K, w p) = 3 := calc
    _ = ∑ _p ∈ K, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP (hKS hp))
      rcases hRawSeed p hp with hx | hy
      · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hx
      · rw [Nat.add_comm 1] at hy
        exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hy
    _ = 3 := by simp [hK]
  have hSatCard : R.card = 2 * K.card := by rw [hRCard, hK]
  have hTailW : (∑ p ∈ R \ K, w p) ≤ 3 * L := calc
    _ ≤ ∑ _p ∈ R \ K, L := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨x, hx, hDiv⟩ := hSource p hp
      exact hLinks U hUS hcU hUHi hUCatalog hKR hSatCard hSupply hSource p hp x hx hDiv
    _ ≤ 3 * L := by simp [hSmall]
  have hAll := Finset.sum_sdiff (f := w) hUS
  have hSplit := Finset.sum_sdiff (f := w) hKR
  change (∑ p ∈ R, w p) + (∑ p ∈ U, w p) = ∑ p ∈ S, w p at hAll
  change (∑ p ∈ R \ K, w p) + (∑ p ∈ K, w p) = ∑ p ∈ R, w p at hSplit
  change (∑ p ∈ U, w p) ≤ 577 at hWeight
  change (∑ p ∈ S, w p) ≤ 580 + 3 * L
  omega

/-- The three small nonseed successors outside the eight-prime prefix each
have weight at most 89, leaving total small binary weight at most 847. -/
theorem core45_near_short_eleven_small_weight_le_847 {n b c : ℕ}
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
    T.card ≤ 20 → G.card = 6 → e < 1138 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 847 := by
  intro P T S G e hCount hG heHi
  have hGrid := core45_near_short_eleven_twelve_pairs h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  exact core45_near_short_eleven_small_weight_le_of_links (L := 89) h hS hm4 he4 hb hCore hc hcD
    hCount hG heHi (by
      intro U _ _ _ _ _ _ _ _ r hr x hx hDiv
      obtain ⟨hxS, hxRaw⟩ := Finset.mem_filter.mp hx
      obtain ⟨hrU, _⟩ := Finset.mem_sdiff.mp hr
      have hrS := (Finset.mem_sdiff.mp hrU).1
      have h122 : 122 ∣ 1 + (11 : ℕ) ^ e := by
        rw [Nat.add_comm 1]
        exact (by decide : 122 ∣ (11 : ℕ) ^ 2 + 1).trans
          (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
      have hSeed : x ∣ 2 ^ padicValNat 2 n + 1 ∨ x ∣ 1 + 11 ^ e := hxRaw.imp
        (fun hd => hd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
        (fun hd => hd.trans (Nat.div_dvd_of_dvd h122))
      exact Nat.le_of_lt_succ (core45_short_eleven_small_seed_successor_weight_lt_90
        h hS hm4 he4 hb hCore hGrid x hxS hSeed r hrS hDiv))

/-- Four exponent pairs remain in the close profiles. -/
def nearShortElevenFourPairs : List (ℕ × ℕ) :=
  [(898,2657),(898,2659),(914,2657),(914,2659)]

private theorem checked_four_pairs :
    nearShortElevenTenPairs.filter (fun row =>
      decide (row.2 ≤ 1197 + shortElevenSmallFactorSuccessorWeightCutoff row.1)) =
      nearShortElevenFourPairs := by decide +kernel

/-- With six large exterior primes in a close profile, the short eleven
window leaves two choices each for the eleven exponent and binary half-index. -/
theorem core45_near_short_eleven_four_pairs {n b c : ℕ}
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
    T.card ≤ 20 → G.card = 6 → e < 1138 → (e, s) ∈ nearShortElevenFourPairs := by
  intro P T G e s hCount hG heHi
  have hGrid := core45_near_short_eleven_ten_pairs h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  have hsNe := core45_binary_half_ne_3041 h hS hm4 he4 hb hCore
  have hW := core45_near_short_eleven_small_weight_le_847 h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  have hCut : s ≤ 1197 + shortElevenSmallFactorSuccessorWeightCutoff e :=
    core45_short_eleven_half_le_of_small_weight (M := 847) h hS hm4 he4 hb hCore hCount hG heHi hsNe hW
  rw [← checked_four_pairs]
  exact List.mem_filter.mpr ⟨hGrid, decide_eq_true hCut⟩

#print axioms core45_near_short_eleven_small_weight_le_of_links
#print axioms core45_near_short_eleven_small_weight_le_847
#print axioms core45_near_short_eleven_four_pairs

end OMA.Erdos1052Z11Core45NearShortElevenFourPairs
