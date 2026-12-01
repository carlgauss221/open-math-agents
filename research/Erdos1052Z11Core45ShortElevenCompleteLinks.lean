import Erdos1052Z11Core45ShortElevenIsolatedLink
import Erdos1052Z11Core45LowElevenRemainingNonseedWeight
import Erdos1052Z11LowElevenBinaryClusterObstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ShortElevenCompleteLinks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeShortElevenCases (core45_six_large_short_eleven_cases)
open OMA.Erdos1052Z11Core45SixLargeShortElevenBinaryCases
  (shortElevenBinaryPairs core45_six_large_short_eleven_binary_cases)
open OMA.Erdos1052Z11Core45ShortElevenIsolatedLink (core45_six_large_short_eleven_isolated_link)
open OMA.Erdos1052Z11Core45LowElevenRemainingNonseedWeight
  (core45_remaining_nonseed_topology_of_isolated_eleven_link)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11LowElevenBinaryClusterObstruction (binary_cluster_impossible_at_3985)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 1600

/-- In the short eleven window each large seed factor supplies a
different nonseed, and these are all the large successor links. -/
theorem core45_six_large_short_eleven_complete_links {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → e < 1138 →
      ∃ y ∈ E, ∃ r ∈ N, ∃ p ∈ N, ∃ q ∈ N, ∃ a ∈ B, ∃ z ∈ B,
        B = {a, z} ∧ N = {r, p, q} ∧ a ≠ z ∧
        r ∣ y + 1 ∧ p ∣ a + 1 ∧ q ∣ z + 1 ∧
        (∀ v ∈ G, ∀ u ∈ G, v ∣ u + 1 →
          (v = r ∧ u = y) ∨ (v = p ∧ u = a) ∨ (v = q ∧ u = z)) := by
  intro P T G m e B E N hCount hG heHi
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let s := m / 2
  let k := m / 4
  change m % 4 = 2 at hm4
  obtain ⟨hB, hE, hN, _⟩ := core45_six_large_short_eleven_cases h hS hm4 he4 hb hCore hCount hG heHi
  obtain ⟨⟨y, hyE, r, hrN, hrDvd, hOnly, hCombined⟩, _⟩ :=
    core45_six_large_short_eleven_isolated_link h hS hm4 he4 hb hCore hCount hG heHi
  change y ∈ E at hyE
  change r ∈ N at hrN
  change 3 * k ≤ (∑ q ∈ N.erase r, w q) + 1913 at hCombined
  have hsLo : 2657 ≤ s := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hkLo : 1328 ≤ k := by dsimp only [k, s] at *; omega
  have hsEq : s = 2 * k + 1 := by dsimp only [k, s]; omega
  have hGrid := (core45_six_large_short_eleven_binary_cases h hS hm4 he4 hb hCore hCount hG heHi).1
  change (e, s) ∈ shortElevenBinaryPairs at hGrid
  have hsHi : s ≤ 3985 := by
    simp [shortElevenBinaryPairs] at hGrid
    omega
  have hmHi : m ≤ 109630 := by dsimp only [s] at hsHi; omega
  have hsCatalog := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore hmHi).1
  obtain ⟨_, p, q, hpq, hPair, hShape⟩ :=
    core45_remaining_nonseed_topology_of_isolated_eleven_link h hS hm4 he4 hb hCore hE hN y hyE r hrN hOnly
  change N.erase r = {p, q} at hPair
  have hpN : p ∈ N :=
    Finset.mem_of_mem_erase (hPair.symm ▸ Finset.mem_insert_self _ _)
  have hqN : q ∈ N :=
    Finset.mem_of_mem_erase (hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [hPair, Finset.sum_pair hpq] at hCombined
  have hTriple : N = {r, p, q} := by
    rw [← hPair, Finset.insert_erase hrN]
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hNPrime (v : ℕ) (hv : v ∈ N) : v.Prime ∧ v ≠ 2 := hP v (hGP (Finset.mem_of_mem_filter _ hv))
  have hBPrime (v : ℕ) (hv : v ∈ B) : v.Prime ∧ v ≠ 2 := hP v (hGP (Finset.mem_of_mem_filter _ hv))
  have hRaw (v : ℕ) (hv : v ∈ B) : v ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hv).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hWeight (v x : ℕ) (hv : v ∈ B) (hx : x ∈ N) (hDiv : x ∣ v + 1) : w x ≤ k + 5 := by
    by_contra! hLarge
    change m / 4 + 5 < padicValNat 2 (x + 1) at hLarge
    exact high_weight_nonseed_supplier_not_binary hm4 (by omega) (hNPrime x hx).1.pos (hBPrime v hv).1
      hDiv (by omega) (hRaw v hv)
  have hImpossible (v : ℕ) (hvB : v ∈ B) (hpDvd : p ∣ v + 1)
      (hLinks : (q ∣ v + 1 ∧ 701 ≤ w p ∧ 701 ≤ w q) ∨ q ∣ p + 1) : False := by
    have hvRaw : v ∣ 2 ^ (2 * (m / 2)) + 1 := by
      rw [show 2 * (m / 2) = m by omega]
      exact hRaw v hvB
    exact binary_cluster_impossible_at_3985 hsCatalog hsHi hsEq hkLo (hBPrime v hvB).1 (hBPrime v hvB).2
      (hNPrime p hpN).1 (hNPrime p hpN).2 (hNPrime q hqN).1 (hNPrime q hqN).2 hpq hvRaw
      hCombined pow_padicValNat_dvd pow_padicValNat_dvd hpDvd hLinks
  obtain ⟨a, haB, z, hzB, haz, hpDvd, hqDvd⟩ :
      ∃ a ∈ B, ∃ z ∈ B, a ≠ z ∧ p ∣ a + 1 ∧ q ∣ z + 1 := by
    rcases hShape with ⟨a, ha, z, hz, hpDvd, hqDvd⟩ | ⟨a, ha, hpDvd, hqDvd⟩
    · by_cases haz : a = z
      · subst z
        have hpWeight := hWeight a p ha hpN hpDvd
        have hqWeight := hWeight a q ha hqN hqDvd
        exact (hImpossible a ha hpDvd (Or.inl ⟨hqDvd, by omega, by omega⟩)).elim
      · exact ⟨a, ha, z, hz, haz, hpDvd, hqDvd⟩
    · exact (hImpossible a ha hpDvd (Or.inr hqDvd)).elim
  change B.card = 2 at hB
  have hBinary : B = {a, z} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset haB (Finset.singleton_subset_iff.mpr hzB)
    · rw [Finset.card_pair haz, hB]
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoElevenSeed⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hSource {v u z : ℕ} (hv : v ∈ G) (hu : u ∈ G) (hz : z ∈ G)
      (hd : v ∣ u + 1) (hd' : v ∣ z + 1) : u = z := by
    have hvP := hGP hv
    obtain ⟨hvPrime, hvTwo⟩ := hP v hvP
    exact hUnique v hvPrime hvTwo (Finset.mem_filter.mp hvP).2 u (hGP hu) z (hGP hz) hd hd'
  have hIntoN {v u : ℕ} (hv : v ∈ G) (hu : u ∈ G) (hd : v ∣ u + 1) : v ∈ N := by
    have hvP := hGP hv
    obtain ⟨hvPrime, hvTwo⟩ := hP v hvP
    have hvEleven := (Finset.mem_filter.mp hvP).2
    exact Finset.mem_filter.mpr ⟨hv,
      fun hBin => hNoBinary v hvPrime hvTwo hvEleven hBin u (hGP hu) hd,
      fun hEl => hNoElevenSeed v hvPrime hvTwo hvEleven hEl u (hGP hu) hd⟩
  refine ⟨y, hyE, r, hrN, p, hpN, q, hqN, a, haB, z, hzB,
    hBinary, hTriple, haz, hrDvd, hpDvd, hqDvd, ?_⟩
  intro v hv u hu hd
  have hvN := hIntoN hv hu hd
  rw [hTriple] at hvN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
  rcases hvN with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, hSource hv hu (Finset.mem_of_mem_filter _ hyE) hd hrDvd⟩
  · exact Or.inr (Or.inl ⟨rfl, hSource hv hu (Finset.mem_of_mem_filter _ haB) hd hpDvd⟩)
  · exact Or.inr (Or.inr ⟨rfl, hSource hv hu (Finset.mem_of_mem_filter _ hzB) hd hqDvd⟩)

#print axioms core45_six_large_short_eleven_complete_links

end OMA.Erdos1052Z11Core45ShortElevenCompleteLinks
