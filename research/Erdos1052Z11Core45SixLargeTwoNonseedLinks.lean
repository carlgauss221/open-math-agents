import Erdos1052Z11SixLargeTwoBinarySingleNonseed
import Erdos1052Z11Core45SixLargeAtTwentyBounds
import Erdos1052Z11Core45FiveLargeSeedWeight
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11HighWeightNonseedSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeTwoBinarySingleNonseed (core45_six_large_two_binary_has_large_nonseed_supplier)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11Core45FiveLargeSeedWeight (core45_twenty_seed_weight_budget)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11GeneralSupplierObstructions (two_nonseed_chain_exceeds_bounds)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (large_seed_support_partition eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

private theorem distinct_mate_of_card_two {A : Finset ℕ} {p : ℕ} (hA : A.card = 2) (hp : p ∈ A) :
    ∃ q ∈ A, p ≠ q ∧ A = {p, q} := by
  have hCard : (A.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp, hA]
  obtain ⟨q, hErase⟩ := Finset.card_eq_one.mp hCard
  have hq : q ∈ A.erase p := hErase.symm ▸ Finset.mem_singleton_self q
  exact ⟨q, (Finset.mem_erase.mp hq).2, (Finset.mem_erase.mp hq).1.symm,
    by rw [← hErase, Finset.insert_erase hp]⟩

/-- In the six-large case with two binary factors and two nonseeds,
there is one binary supplier and one eleven supplier. The other factors
of the two seeds supply no large exterior primes. -/
theorem core45_six_large_two_nonseed_links {n b : ℕ}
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
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → N.card = 2 →
      ∃ p ∈ B, ∃ q ∈ N, ∃ r ∈ N, ∃ y ∈ E, ∃ p' ∈ B, ∃ y' ∈ E,
        p ≠ p' ∧ q ≠ r ∧ y ≠ y' ∧ B = {p, p'} ∧ N = {q, r} ∧ E = {y, y'} ∧
        q ∣ p + 1 ∧ w q ≤ m / 4 + 5 ∧ m - m / 4 - 2488 ≤ w r ∧
        m - 2483 ≤ w q + w r ∧ r + 1 ≤ y ∧ r ∣ y + 1 ∧
        (∀ u ∈ G, u ∣ p + 1 → u = q) ∧ (∀ u ∈ G, u ∣ y + 1 → u = r) ∧
        (∀ u ∈ G, ¬ u ∣ p' + 1) ∧ (∀ u ∈ G, ¬ u ∣ y' + 1) ∧
        (∀ u ∈ G, ∀ v ∈ G, u ∣ v + 1 → (u = q ∧ v = p) ∨ (u = r ∧ v = y)) := by
  intro P T G m e B E N w hCount hG hB hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let U := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  change m % 4 = 2 at hm4
  obtain ⟨hProd, hmUpper, _⟩ := core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG
  obtain ⟨p, hpB, q, hqN, hqDvd, hqWeight⟩ :=
    core45_six_large_two_binary_has_large_nonseed_supplier h hS hm4 he4 hb hCore
      hCount hG hB hmUpper hProd
  change p ∈ B at hpB
  change q ∈ N at hqN
  change w q ≤ m / 4 + 5 at hqWeight
  obtain ⟨r, hrN, hqr, hNPair⟩ := distinct_mate_of_card_two hN hqN
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hmLo : 5314 ≤ m := by omega
  obtain ⟨hU, hVal⟩ := core45_twenty_seed_weight_budget h hS hm4 he4 hb hCore hCount
  change U.card ≤ 20 - G.card at hU
  change m ≤ 379 + (G.card - N.card) + (U.card + 150 * (20 - G.card - U.card)) +
    ∑ p ∈ N, w p at hVal
  have hBudget : m ≤ 2483 + ∑ p ∈ N, w p := by omega
  rw [hNPair, Finset.sum_pair hqr] at hBudget
  have hCombined : m - 2483 ≤ w q + w r := by omega
  have hrWeight : m - m / 4 - 2488 ≤ w r := by omega
  have hrHeavy : m / 4 + 6 ≤ w r := by omega
  obtain ⟨hPrimeG, hNext, _, hBinCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0) h hS hm4 he4 hb hCore
      (by change 12 * (0 + 6) ≤ m; omega)
  have hpG : p ∈ G := Finset.mem_of_mem_filter _ hpB
  have hqG : q ∈ G := Finset.mem_of_mem_filter _ hqN
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hpRaw : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  obtain ⟨y, hyG, hrAfter, hrDvd⟩ := hNext r hrN
  change y ∈ G at hyG
  obtain ⟨hrPrime, hrTwo⟩ := hPrimeG r hrG
  have hyNoBinary : ¬ y ∣ 2 ^ m + 1 :=
    high_weight_nonseed_supplier_not_binary hm4 (by omega) hrPrime.pos
      (hPrimeG y hyG).1 hrDvd hrHeavy
  have hyRaw : y ∣ 1 + 11 ^ e := by
    by_contra hyNoEleven
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyG, hyNoBinary, hyNoEleven⟩
    have hyq : y = q := by
      rcases Finset.mem_insert.mp (hNPair ▸ hyN) with hEq | hEq
      · exact hEq
      · have hyEq := Finset.mem_singleton.mp hEq
        omega
    obtain ⟨hqPrime, hqTwo⟩ := hPrimeG q hqG
    obtain ⟨hpPrime, hpTwo⟩ := hPrimeG p hpG
    have hqTwice := two_mul_le hqPrime hqTwo hpPrime hpTwo hqDvd
    have hqAfter : q + 1 ≤ p := by
      have hqLo := hqPrime.two_le
      omega
    have hTooLarge : (2 : ℕ) ^ (m / 2 + 1) < p :=
      two_nonseed_chain_exceeds_bounds hrPrime hrTwo (hyq ▸ hrDvd) hqAfter (by
        change m / 2 + 1 + 1 < w r + w q
        omega)
    exact (hBinCap p hpG hpRaw).not_gt hTooLarge
  have hyE : y ∈ E := Finset.mem_filter.mpr
    ⟨hyG, (eleven_normalized_dvd_iff he4 (hPrimeG y hyG).1 (hBig y hyG)).mpr hyRaw⟩
  obtain ⟨hPartition, hBE, hBN, hEN⟩ :=
    large_seed_support_partition (fun p hp => (hPrimeG p hp).1) hBig hm4 he4
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change G = (B ∪ E) ∪ N at hPartition
  change Disjoint B E at hBE
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hCard : G.card = B.card + E.card + N.card := by
    rw [← Finset.card_union_of_disjoint hBE, ← Finset.card_union_of_disjoint hBEN, ← hPartition]
  have hE : E.card = 2 := by omega
  obtain ⟨p', hp'B, hpp', hBPair⟩ := distinct_mate_of_card_two hB hpB
  obtain ⟨y', hy'E, hyy', hEPair⟩ := distinct_mate_of_card_two hE hyE
  have hp'G : p' ∈ G := Finset.mem_of_mem_filter _ hp'B
  have hy'G : y' ∈ G := Finset.mem_of_mem_filter _ hy'E
  have hpy : p ≠ y := fun heq => Finset.disjoint_left.mp hBE hpB (heq.symm ▸ hyE)
  have hp'y : p' ≠ y := fun heq => Finset.disjoint_left.mp hBE hp'B (heq.symm ▸ hyE)
  have hy'p : y' ≠ p := fun heq => Finset.disjoint_left.mp hBE hpB (heq ▸ hy'E)
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hNoEleven (u : ℕ) (hu : u ∈ G) : u ∉ ({11} : Finset ℕ) :=
    (Finset.mem_filter.mp (hGP hu)).2
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoElevenSeed⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hIntoN {u v : ℕ} (hu : u ∈ G) (hv : v ∈ G) (hd : u ∣ v + 1) : u ∈ N := by
    obtain ⟨huPrime, huTwo⟩ := hPrimeG u hu
    exact Finset.mem_filter.mpr ⟨hu,
      fun hBin => hNoBinary u huPrime huTwo (hNoEleven u hu) hBin v (hGP hv) hd,
      fun hEl => hNoElevenSeed u huPrime huTwo (hNoEleven u hu) hEl v (hGP hv) hd⟩
  have hSource {u v z : ℕ} (hu : u ∈ G) (hv : v ∈ G) (hz : z ∈ G)
      (hd : u ∣ v + 1) (hd' : u ∣ z + 1) : v = z := by
    obtain ⟨huPrime, huTwo⟩ := hPrimeG u hu
    exact hUnique u huPrime huTwo (hNoEleven u hu) v (hGP hv) z (hGP hz) hd hd'
  have hAllLinks : ∀ u ∈ G, ∀ v ∈ G, u ∣ v + 1 →
      (u = q ∧ v = p) ∨ (u = r ∧ v = y) := by
    intro u hu v hv hd
    rcases Finset.mem_insert.mp (hNPair ▸ hIntoN hu hv hd) with rfl | huR
    · exact Or.inl ⟨rfl, hSource hqG hv hpG hd hqDvd⟩
    · obtain rfl := Finset.mem_singleton.mp huR
      exact Or.inr ⟨rfl, hSource hrG hv hyG hd hrDvd⟩
  have hOnlyP : ∀ u ∈ G, u ∣ p + 1 → u = q := by
    intro u hu hd
    exact (hAllLinks u hu p hpG hd).elim And.left fun hr => (hpy hr.2).elim
  have hOnlyY : ∀ u ∈ G, u ∣ y + 1 → u = r := by
    intro u hu hd
    exact (hAllLinks u hu y hyG hd).elim (fun hq => (hpy hq.2.symm).elim) And.left
  have hNoneP' : ∀ u ∈ G, ¬ u ∣ p' + 1 := by
    intro u hu hd
    exact (hAllLinks u hu p' hp'G hd).elim (fun hq => hpp'.symm hq.2) (fun hr => hp'y hr.2)
  have hNoneY' : ∀ u ∈ G, ¬ u ∣ y' + 1 := by
    intro u hu hd
    exact (hAllLinks u hu y' hy'G hd).elim (fun hq => hy'p hq.2) (fun hr => hyy'.symm hr.2)
  exact ⟨p, hpB, q, hqN, r, hrN, y, hyE, p', hp'B, y', hy'E, hpp', hqr, hyy',
    hBPair, hNPair, hEPair, hqDvd, hqWeight, hrWeight, hCombined, hrAfter, hrDvd,
    hOnlyP, hOnlyY, hNoneP', hNoneY', hAllLinks⟩

#print axioms core45_six_large_two_nonseed_links

end OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks
