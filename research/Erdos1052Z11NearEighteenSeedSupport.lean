import Erdos1052Z11NearEighteenTenSmall
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEighteenSeedSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenTenSmall
  (core45_near_eighteen_large_and_small core45_near_eighteen_ten_small_with_gap)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (large_seed_support_partition binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1000

private theorem eleven_quotient_gt_near_small_product {e : ℕ} (he : 382 ≤ e) :
    10 ^ 310 < (1 + 11 ^ e : ℕ) / 122 := by
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (by decide : 0 < (122 : ℕ))).mpr
  have hCompare : (10 ^ 310 + 1) * (122 : ℕ) ≤ 11 ^ 382 := by decide +kernel
  exact (hCompare.trans (Nat.pow_le_pow_right (by decide) he)).trans (Nat.le_add_left _ 1)

/-- The large exterior primes partition by seed support. Each large seed
divisor contributes exactly one to the binary valuation of the balance. -/
theorem core45_near_support_and_binary_budget_at_eighteen {n b c : ℕ}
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
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 18 → G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N ∧
      2 ≤ B.card ∧ 1 ≤ E.card ∧ (∃ r ∈ N, 10 ^ 77 < r) ∧
      N.card ≤ G.card - 3 ∧ N.card ≤ 5 ∧
      m = 379 + (∑ p ∈ S, w p) + B.card + E.card + (∑ p ∈ N, w p) ∧
      m ≤ 1374 + (∑ p ∈ N, w p) ∧ m + N.card ≤ 1375 + (∑ p ∈ N, w p) ∧
      (G.card = 8 → (∏ p ∈ S, p) ≤ 10 ^ 265 ∧ (∑ p ∈ S, w p) ≤ 840 ∧
        m + N.card ≤ 1227 + (∑ p ∈ N, w p)) := by
  intro P T S G m e B E N w hCount
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hTCard, hGMin, hGMax, hSProd, hSWeight⟩ :=
    core45_near_eighteen_large_and_small h hS hm4 he4 hb hCore hc hcD hCount
  change T.card = 18 at hTCard
  change 7 ≤ G.card at hGMin
  change G.card ≤ 8 at hGMax
  change (∏ p ∈ S, p) ≤ 10 ^ 310 at hSProd
  change (∑ p ∈ S, w p) ≤ 989 at hSWeight
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (hTP hp)).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (hGT hp)
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hSeedDvd, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ (∏ p ∈ T, p) at hSeedDvd
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hGCard : G.card = B.card + E.card + N.card := by
    have hCards := congrArg Finset.card hPart
    rwa [Finset.card_union_of_disjoint hBEN, Finset.card_union_of_disjoint hBE] at hCards
  have hB : 2 ≤ B.card := by
    have hLarge := (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).2
    change 2 ≤ ((T.filter (fun p => p ∣ X)).filter (fun p => 10 ^ 45 < p)).card at hLarge
    simpa only [B, G, Finset.filter_filter, and_comm] using hLarge
  have hEleven : 1 ≤ E.card := by
    have heLo : 382 ≤ e := by
      have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
      change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
      omega
    have hY : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hSeedDvd
    obtain ⟨y, hy, hyY⟩ := exists_factor_outside_prefix (show S ⊆ T from Finset.filter_subset _ _)
      hPrimeT hY (hSProd.trans_lt (eleven_quotient_gt_near_small_product heLo))
    obtain ⟨hyT, hyOut⟩ := Finset.mem_sdiff.mp hy
    have hyG : y ∈ G :=
      Finset.mem_filter.mpr ⟨hyT, lt_of_not_ge fun hyLo => hyOut (Finset.mem_filter.mpr ⟨hyT, hyLo⟩)⟩
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyG, hyY⟩⟩
  have hNonseed : ∃ r ∈ N, 10 ^ 77 < r := by
    obtain ⟨r, hrT, _, _, _, _, _, _, _, hrBig, hrNoBinary, hrNoEleven, _⟩ :=
      core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
    have hrG : r ∈ G := Finset.mem_filter.mpr
      ⟨hrT, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hrBig⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hrG, hrNoBinary, hrNoEleven⟩, hrBig⟩
  have hNPos : 0 < N.card := Finset.card_pos.mpr ⟨_, hNonseed.choose_spec.1⟩
  have hSeedWeight (p : ℕ) (hp : p ∈ B ∪ E) : w p = 1 := by
    rcases Finset.mem_union.mp hp with hpB | hpE
    · have hpG : p ∈ G := Finset.mem_of_mem_filter _ hpB
      obtain ⟨hpPrime, hpTwo⟩ := hP p (hTP (hGT hpG))
      have hRaw := (binary_normalized_dvd_iff hm4 hpPrime
        ((by decide : (5 : ℕ) ≤ 122).trans_lt (hBig p hpG))).mp (Finset.mem_filter.mp hpB).2
      exact binary_weight_of_even_seed hpPrime hpTwo (by omega) hRaw
    · have hpG : p ∈ G := Finset.mem_of_mem_filter _ hpE
      obtain ⟨hpPrime, hpTwo⟩ := hP p (hTP (hGT hpG))
      have hRaw := (eleven_normalized_dvd_iff he4 hpPrime (hBig p hpG)).mp (Finset.mem_filter.mp hpE).2
      exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hRaw)
  have hSeedSum : (∑ p ∈ B ∪ E, w p) = B.card + E.card := calc
    _ = ∑ _p ∈ B ∪ E, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = (B ∪ E).card := by simp
    _ = _ := Finset.card_union_of_disjoint hBE
  have hSmallLarge : (∑ p ∈ S, w p) + ∑ p ∈ G, w p = ∑ p ∈ T, w p := by
    simpa only [S, G, not_le] using Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ (10 : ℕ) ^ 45) w
  have hLargeSum : (∑ p ∈ G, w p) = B.card + E.card + ∑ p ∈ N, w p := by
    rw [hPart, Finset.sum_union hBEN, hSeedSum]
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  have hExact : m = 379 + (∑ p ∈ S, w p) + B.card + E.card + (∑ p ∈ N, w p) := by omega
  have hEight (hCard : G.card = 8) :
      (∏ p ∈ S, p) ≤ 10 ^ 265 ∧ (∑ p ∈ S, w p) ≤ 840 ∧
        m + N.card ≤ 1227 + (∑ p ∈ N, w p) := by
    obtain ⟨U, hUT, hUCard, hULo, hUW, hUProd, _⟩ :=
      core45_near_eighteen_ten_small_with_gap h hS hm4 he4 hb hCore hc hcD hCount
    have hUS : U ⊆ S := fun p hp =>
      Finset.mem_filter.mpr ⟨hUT hp, (hULo p hp).le.trans (by decide)⟩
    have hSplitCard : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    have hEq : U = S := Finset.eq_of_subset_of_card_le hUS (by omega)
    have hWeight : (∑ p ∈ S, w p) ≤ 840 := hEq ▸ hUW
    exact ⟨hEq ▸ hUProd, hWeight, by omega⟩
  have hBudget : m + N.card ≤ 1375 + (∑ p ∈ N, w p) := by
    by_cases hCard : G.card = 8
    · have hSmaller := (hEight hCard).2.2
      omega
    · omega
  exact ⟨hPart, hBE, hBN, hEN, hB, hEleven, hNonseed, by omega, by omega, hExact,
    by omega, hBudget, hEight⟩

#print axioms core45_near_support_and_binary_budget_at_eighteen

end OMA.Erdos1052Z11NearEighteenSeedSupport
