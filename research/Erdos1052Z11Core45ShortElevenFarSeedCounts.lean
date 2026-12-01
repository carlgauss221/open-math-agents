import Erdos1052Z11Core45ShortElevenCompleteLinks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ShortElevenFarSeedCounts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeShortElevenCases (core45_six_large_short_eleven_cases)
open OMA.Erdos1052Z11Core45ShortElevenIsolatedLink (core45_six_large_short_eleven_isolated_link)
open OMA.Erdos1052Z11Core45ShortElevenCompleteLinks (core45_six_large_short_eleven_complete_links)
open OMA.Erdos1052Z11Core45ShortElevenCofactor (core45_short_eleven_seed_cofactor)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget (core45_six_large_joint_seed_prefix_weight_budget)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_at_838_842_898_914)
open OMA.Erdos1052Z11SixLargeEarlySmallBinarySupport (core45_six_large_early_small_binary_support)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases (core45_six_large_three_nonseed_exterior_weight)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11LowElevenSuccessorWeight
  (shortElevenSmallFactorSuccessorWeightCutoff short_eleven_successor_weight_impossible_of_small_factor)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 1600

/-- In the distant short-eleven profiles the two seeds have at most four
small factors in total, and exactly three at the two smallest exponents.
The large successor supplied by eleven has weight at least 1342. -/
theorem core45_far_short_eleven_small_seed_counts {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let U := S.filter (fun p => p ∣ Y)
    let V := S.filter (fun p => p ∣ X)
    let _B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → e < 1138 →
      U.card + V.card ≤ 4 ∧
      ((e = 838 ∨ e = 842) → U.card = 1 ∧ V.card = 2) ∧
      ∃ y ∈ E, ∃ r ∈ N, r ∣ y + 1 ∧ 1342 ≤ padicValNat 2 (r + 1) ∧
        ∀ p ∈ N.erase r, 1101 ≤ padicValNat 2 (p + 1) := by
  intro P T S G m e X Y U V B E N hCount hG heHi
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let W := ∑ p ∈ S, w p
  let s := m / 2
  let k := m / 4
  let C := shortElevenSmallFactorSuccessorWeightCutoff e
  change m % 4 = 2 at hm4
  obtain ⟨hB, hE, hN, heCases⟩ := core45_six_large_short_eleven_cases h hS hm4 he4 hb hCore hCount hG heHi
  change N.card = 3 at hN
  change e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914 at heCases
  have hsCases : s = 2657 ∨ s = 2659 :=
    (core45_six_large_short_eleven_isolated_link h hS hm4 he4 hb hCore hCount hG heHi).2 hAbsent
  have hsLo : 2657 ≤ s := by omega
  have hsRel : m = 2 * s ∧ s = 2 * k + 1 := by dsimp only [s, k]; omega
  have hkLo : 1328 ≤ k := by omega
  have hsMem : s ∈ ({2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) := by
    rcases hsCases with hs | hs <;> rw [hs] <;> decide
  have hV : 2 ≤ V.card :=
    (core45_six_large_early_small_binary_support h hS hm4 he4 hb hCore hCount hG hB hsMem).2 (by omega)
  have hU : 0 < U.card := Finset.card_pos.mpr
    (core45_eleven_small_factor_of_single_large_at_838_842_898_914 h hS hm4 he4 hb hCore hE heCases)
  have htPrime : (e / 2).Prime :=
    (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.2 hE
  have hBudget : W + 149 * (U.card + V.card) ≤ 1370 :=
    (core45_six_large_joint_seed_prefix_weight_budget h hS hm4 he4 hb hCore
      hCount hG htPrime (by omega)).2 hAbsent
  obtain ⟨y, hyE, r, hrN, p, hpN, q, hqN, a, haB, z, hzB, _, hTriple, _, hrDvd, hpDvd, hqDvd, _⟩ :=
    core45_six_large_short_eleven_complete_links h hS hm4 he4 hb hCore hCount hG heHi
  change N = {r, p, q} at hTriple
  have hpq : p ≠ q := by
    rintro rfl
    have hSing : ({p, p} : Finset ℕ) = {p} := by ext x; simp
    rw [hTriple, hSing] at hN
    have hPair := Finset.card_insert_le r ({p} : Finset ℕ)
    rw [Finset.card_singleton] at hPair
    omega
  have hrFresh : r ∉ ({p, q} : Finset ℕ) := by
    intro hr
    rw [hTriple, Finset.insert_eq_of_mem hr, Finset.card_pair hpq] at hN
    omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrime {v : ℕ} (hv : v ∈ G) : v.Prime := (hP v (hGP hv)).1
  obtain ⟨d, hd, hdY, _⟩ := core45_short_eleven_seed_cofactor h hS hm4 he4 hb hCore hE heCases y hyE
  have hrHi : w r < C := by
    by_contra! hLarge
    exact short_eleven_successor_weight_impossible_of_small_factor heCases hd
      (hPrime (Finset.mem_of_mem_filter _ hyE)).pos hdY hrDvd
      ((pow_dvd_pow 2 hLarge).trans pow_padicValNat_dvd)
  have hHigh {v x : ℕ} (hv : v ∈ B) (hx : x ∈ N) (hxDiv : x ∣ v + 1) : w x ≤ k + 5 := by
    by_contra! hLarge
    have hvRaw : v ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hv).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    exact high_weight_nonseed_supplier_not_binary hm4 (by omega)
      (hPrime (Finset.mem_of_mem_filter _ hx)).pos (hPrime (Finset.mem_of_mem_filter _ hv))
      hxDiv (by change m / 4 + 5 < w x; omega) hvRaw
  have hpHi := hHigh haB hpN hpDvd
  have hqHi := hHigh hzB hqN hqDvd
  have hSplit := core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  change m = W + (∑ x ∈ N, w x) + 382 at hSplit
  rw [hTriple, Finset.sum_insert hrFresh, Finset.sum_pair hpq] at hSplit
  have hrLo : s ≤ W + w r + 392 := by omega
  have hCMax : C ≤ 1576 := by
    dsimp only [C]
    rcases heCases with he | he | he | he <;> rw [he] <;> decide
  have hCardFour : U.card + V.card ≤ 4 := by omega
  have hSmallCount (he : e = 838 ∨ e = 842) : U.card = 1 ∧ V.card = 2 := by
    have hCSmall : C ≤ 1451 := by
      dsimp only [C]
      rcases he with he | he <;> rw [he] <;> decide
    omega
  have hrLower : 1342 ≤ w r := by omega
  refine ⟨hCardFour, hSmallCount, y, hyE, r, hrN, hrDvd, hrLower, ?_⟩
  intro t ht
  rw [hTriple, Finset.erase_insert hrFresh] at ht
  have htCases : t = p ∨ t = q := by simpa only [Finset.mem_insert, Finset.mem_singleton] using ht
  rcases htCases with heq | heq
  · rw [heq]
    change 1101 ≤ w p
    omega
  · rw [heq]
    change 1101 ≤ w q
    omega

#print axioms core45_far_short_eleven_small_seed_counts

end OMA.Erdos1052Z11Core45ShortElevenFarSeedCounts
