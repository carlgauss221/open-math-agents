import Erdos1052Z11Core45LowElevenLinkedBinaryCases
import Erdos1052Z11Core45SixLargeElevenLinkDichotomy
import Erdos1052Z11Core45SixLargeWithoutElevenLink
import Erdos1052Z11LowElevenBinaryClusterObstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases (core45_six_large_three_nonseed_exterior_weight)
open OMA.Erdos1052Z11Core45SixLargeElevenLinkDichotomy (core45_six_large_three_nonseed_eleven_exponent_of_link)
open OMA.Erdos1052Z11Core45SixLargeLowElevenWithoutLink (core45_six_large_low_eleven_exponent_without_link)
open OMA.Erdos1052Z11Core45SixLargeWithoutElevenLink (core45_six_large_no_eleven_link_topology)
open OMA.Erdos1052Z11Core45SixLargeNoElevenLinkCases (core45_six_large_without_eleven_link_index_cases)
open OMA.Erdos1052Z11LowElevenBinaryClusterObstruction (binary_cluster_impossible_at_3985)
open OMA.Erdos1052Z11SixLargeLowElevenSmallWeights
  (core45_six_large_small_weight_at_382 core45_six_large_small_weight_at_386)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1600

/-- With two binary seeds and three large nonseeds, the two binary factors
alone cannot supply the three nonseeds. The eleven link forces e ≥ 838. -/
theorem core45_six_large_three_nonseed_requires_eleven_link {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → E.card = 1 → N.card = 3 →
      (∃ y ∈ E, ∃ r ∈ N, r ∣ y + 1) ∧ 838 ≤ e := by
  intro P T G m e B E N hCount hG hB hE hN
  suffices hLink : ∃ y ∈ E, ∃ r ∈ N, r ∣ y + 1 from
    ⟨hLink, core45_six_large_three_nonseed_eleven_exponent_of_link h hS hm4 he4 hb hCore
      hCount hG hE hN hLink⟩
  by_contra hNone
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let k := m / 4
  change m % 4 = 2 at hm4
  have hNoLink : ∀ r ∈ N, ∀ y ∈ E, ¬ r ∣ y + 1 := fun r hr y hy hd => hNone ⟨y, hy, r, hr, hd⟩
  have hLow := core45_six_large_low_eleven_exponent_without_link h hS hm4 he4 hb hCore
    hCount hG hB hE hN hNoLink
  change e = 382 ∨ e = 386 at hLow
  have hSmall : (∑ p ∈ S, w p) ≤ 1528 := by
    rcases hLow with he382 | he386
    · exact (core45_six_large_small_weight_at_382 h hS hm4 he4 hb hCore hCount hG he382).1
    · exact (core45_six_large_small_weight_at_386 h hS hm4 he4 hb hCore hCount hG hE he386).1.trans (by decide)
  have hBounds := (core45_six_large_without_eleven_link_index_cases h hS hm4 he4 hb hCore
    hCount hG hB hE hN hNoLink).1.1
  change m + 596 * (S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)).card ≤ 7970 at hBounds
  have hmHi : m ≤ 7970 := by omega
  have hmLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hkLo : 1328 ≤ k := by dsimp [k]; omega
  have hmEq : m = 4 * k + 2 := by dsimp [k]; omega
  have hCat := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore (hmHi.trans (by decide))).1
  obtain ⟨_, _, _, v, hvB, t, _, p, hpN, q, hqN, _, _, htp, htq, hpq, hNTriple, _, htW, hShape⟩ :=
    core45_six_large_no_eleven_link_topology h hS hm4 he4 hb hCore hCount hG hB hN hNoLink
  have hVal := core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  change m = (∑ p ∈ S, w p) + (∑ p ∈ N, w p) + 382 at hVal
  change N = {t, p, q} at hNTriple
  rw [hNTriple, Finset.sum_insert (by simp [htp, htq]), Finset.sum_pair hpq] at hVal
  change w t ≤ k + 5 at htW
  have hCombined : 3 * k ≤ w p + w q + 1913 := by omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hvPrime := hP v (hGP (Finset.mem_of_mem_filter _ hvB))
  have hpPrime := hP p (hGP (Finset.mem_of_mem_filter _ hpN))
  have hqPrime := hP q (hGP (Finset.mem_of_mem_filter _ hqN))
  have hvRaw : v ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hvB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hSingle (r : ℕ) (hr : r.Prime) (hrDvd : r ∣ v + 1) : w r ≤ k + 5 := by
    by_contra! hLarge
    change m / 4 + 5 < padicValNat 2 (r + 1) at hLarge
    exact high_weight_nonseed_supplier_not_binary hm4 (by omega) hr.pos hvPrime.1 hrDvd (by omega) hvRaw
  have hpDvd := hShape.elim And.left And.left
  have hCase : (q ∣ v + 1 ∧ 701 ≤ w p ∧ 701 ≤ w q) ∨ q ∣ p + 1 := by
    rcases hShape with ⟨hpV, hqV⟩ | ⟨_, hChain⟩
    · have hpW := hSingle p hpPrime.1 hpV
      have hqW := hSingle q hqPrime.1 hqV
      exact Or.inl ⟨hqV, by omega, by omega⟩
    · exact Or.inr hChain
  have hRawHalf : v ∣ 2 ^ (2 * (m / 2)) + 1 := by
    rw [show 2 * (m / 2) = m by omega]
    exact hvRaw
  exact binary_cluster_impossible_at_3985 hCat (by omega) (by omega) hkLo
    hvPrime.1 hvPrime.2 hpPrime.1 hpPrime.2 hqPrime.1 hqPrime.2 hpq
    hRawHalf hCombined pow_padicValNat_dvd pow_padicValNat_dvd hpDvd hCase

#print axioms core45_six_large_three_nonseed_requires_eleven_link

end OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
