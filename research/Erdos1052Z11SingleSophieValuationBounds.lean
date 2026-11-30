import Erdos1052Z11TwoBinarySuccessorCongruence
import Erdos1052Z11OffSingletonBinarySupplier
import Erdos1052Z11HighSophieIndexChecks
import Erdos1052Z11SingleSophieBinaryCatalogs
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleSophieValuationBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11DoubleFoldedSuccessors (core45_large_successor_product_dvd_of_double_fold)
open OMA.Erdos1052Z11TwoLargeBinarySophieCofactors (core45_single_sophie_cofactors)
open OMA.Erdos1052Z11OffSingletonBinarySupplier (core45_off_singleton_binary_supplier)
open OMA.Erdos1052Z11LargeNonseedBinarySupplier (core45_off_binary_product_of_unique_nonseed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (core45_five_large_support_distribution)
open OMA.Erdos1052Z11TwoBinarySuccessorCongruence (core45_five_large_eleven_ceiling_after_sophie_congruence)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_small_product_bounds)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_small_exterior_product_le_442)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
  (farFiveLargeHalfIndexPairs nearFiveLargeHalfIndexPairs
   core45_far_five_large_half_index_pair_mem core45_near_five_large_half_index_pair_mem)
open OMA.Erdos1052Z11HighSophieIndexChecks (far_high_sophie_index_check near_high_sophie_index_check)
open OMA.Erdos1052Z11SingleSophieBinaryCatalogs
  (farSingleSophieBinaryIndices nearSingleSophieBinaryIndices)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core45_den_le from Erdos1052Z11Core45ReducedDenominator
open private divisor_strip_seed_powers from Erdos1052Z11TwoBinarySuccessorCongruence

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 8500

/-- In either surviving support pattern a Sophie factor has one large
prime whose successor is unnecessary for all the large nonseed divisors. -/
private theorem single_sophie_factor_with_suppliers_elsewhere {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let s := m / 2
    let X := (2 ^ m + 1) / 5
    let Q := T.filter (fun p => p ∣ X)
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ S, p) ≤ 10 ^ 442 →
      ∃ u ∈ B, ∃ d : ℕ, 0 < d ∧ d ≤ 5 * (∏ p ∈ S ∩ Q, p) ∧
        (sophieMinus s = u * d ∨ sophiePlus s = u * d) ∧
        (∏ r ∈ N, r) ∣ (∏ p ∈ G \ ({u} : Finset ℕ), (p + 1)) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  let B := G.filter (fun p => p ∣ X)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let V := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  change T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ S, p) ≤ 10 ^ 442 →
    ∃ u ∈ B, ∃ d : ℕ, 0 < d ∧ d ≤ 5 * (∏ p ∈ S ∩ Q, p) ∧
      (sophieMinus s = u * d ∨ sophiePlus s = u * d) ∧
      (∏ r ∈ N, r) ∣ (∏ p ∈ G \ ({u} : Finset ℕ), (p + 1))
  intro hCount hG hSmall
  have hOne : V.card = 1 :=
    (core45_five_large_eleven_ceiling_after_sophie_congruence h hS hm4 he4 hb hCore hCount hG).1
  have hCofactors := core45_single_sophie_cofactors h hS hm4 he4 hb hCore hSmall
  rcases core45_five_large_support_distribution h hS hm4 he4 hb hCore hCount hG with
    ⟨hB, _, hN⟩ | ⟨_, hV, _⟩ | ⟨hB, _, hN⟩
  · obtain ⟨u, hu, hOff⟩ := core45_off_singleton_binary_supplier
      h hS hm4 he4 hb hCore hCount hG hB hN
    obtain ⟨d, hd, hdLe, hFactor⟩ := hCofactors.1 hB u hu
    exact ⟨u, hu, d, hd, hdLe, hFactor, hOff⟩
  · exact False.elim ((by decide : (1 : ℕ) ≠ 2) (hOne.symm.trans hV))
  · obtain ⟨u, hu, d, hd, hdLe, hFactor⟩ := hCofactors.2 hB
    have hSub : G \ B ⊆ G \ ({u} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpG, hpB⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_sdiff.mpr ⟨hpG, fun hpU => hpB ((Finset.mem_singleton.mp hpU).symm ▸ hu)⟩
    have hOff := core45_off_binary_product_of_unique_nonseed h hS hm4 he4 hb hCore hCount hG hN
    exact ⟨u, hu, d, hd, hdLe, hFactor, hOff.trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hSub)⟩

/-- The Sophie factor size and residue tests give a lower bound for the
product of the small divisors of the normalized binary seed. -/
theorem core45_small_binary_support_gt_of_sophie_checks {n b M A k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hM : M ≤ 10 ^ 442)
    (hChecks :
      let s := padicValNat 2 n / 2
      let L := 10 * 11 ^ (k - 1) * (10 ^ 194 * M)
      L < sophieMinus s ∧ L < sophiePlus s ∧
        ∀ d : ℕ, 0 < d → d ≤ 5 * A →
          (¬ 11 ^ k ∣ sophieMinus s + d) ∧ (¬ 11 ^ k ∣ sophiePlus s + d)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Q := T.filter (fun p => p ∣ X)
    T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ S, p) ≤ M → A < (∏ p ∈ S ∩ Q, p) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let B := G.filter (fun p => p ∣ X)
  let Q := T.filter (fun p => p ∣ X)
  let F := T.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let S₀ := S \ (Q ∪ F)
  let D := (∏ p ∈ C, W p).den
  let K := D * (∏ p ∈ S₀, p)
  let L := (11 : ℕ) ^ (k - 1)
  change T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ S, p) ≤ M → A < (∏ p ∈ S ∩ Q, p)
  intro hCount hG hSmall
  by_contra! hBinaryCap
  obtain ⟨hSizeMinus, hSizePlus, hResidues⟩ := hChecks
  obtain ⟨u, hu, d, hd, hdLe, hFactor, hOff⟩ :=
    single_sophie_factor_with_suppliers_elsewhere h hS hm4 he4 hb hCore
      hCount hG (hSmall.trans hM)
  change u ∈ B at hu
  change d ≤ 5 * (∏ p ∈ S ∩ Q, p) at hdLe
  change (∏ r ∈ N, r) ∣ (∏ p ∈ G \ ({u} : Finset ℕ), (p + 1)) at hOff
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _ : S ⊆ T).trans Finset.sdiff_subset
  have hpPos (p : ℕ) (hp : p ∈ S) : 0 < p := (hP p (hSP hp)).1.pos
  have hK : 0 < K := Nat.mul_pos (Rat.den_pos _) (Finset.prod_pos fun p hp =>
    hpPos p (Finset.mem_sdiff.mp hp).1)
  have hD : D ≤ 10 ^ 194 := core45_den_le b hb
  have hDProd : (∏ p ∈ S ∩ Q, p) * (∏ p ∈ S₀, p) ≤ M := by
    have hDisj : Disjoint (S ∩ Q) S₀ := Finset.disjoint_left.mpr fun p hp h0 =>
      (Finset.mem_sdiff.mp h0).2 (Finset.mem_union_left _ (Finset.mem_inter.mp hp).2)
    have hSub : (S ∩ Q) ∪ S₀ ⊆ S := Finset.union_subset Finset.inter_subset_left Finset.sdiff_subset
    rw [← Finset.prod_union hDisj]
    exact (Finset.prod_le_prod_of_subset_of_one_le hSub (fun p _ => Nat.zero_le p)
      fun p hp _ => hpPos p hp).trans hSmall
  have hdA : d ≤ 5 * A := hdLe.trans (Nat.mul_le_mul_left 5 hBinaryCap)
  obtain ⟨f, hf, hSize, hResidue⟩ :
      ∃ f : ℕ, f = u * d ∧ 10 * L * (10 ^ 194 * M) < f ∧ ¬ 11 ^ k ∣ f + d := by
    rcases hFactor with hMinus | hPlus
    · exact ⟨sophieMinus s, hMinus, hSizeMinus, (hResidues d hd hdA).1⟩
    · exact ⟨sophiePlus s, hPlus, hSizePlus, (hResidues d hd hdA).2⟩
  have huG : u ∈ G := Finset.mem_of_mem_filter _ hu
  have huP : u ∈ P := (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ huG)).1
  obtain ⟨huPrime, huTwo⟩ := hP u huP
  have huSeed : u ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hu).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have huWeight : padicValNat 2 (u + 1) = 1 :=
    binary_weight_of_even_seed huPrime huTwo (by change m % 4 = 2 at hm4; omega) huSeed
  have hU11 : k ≤ padicValNat 11 (u + 1) := by
    by_contra! hLo
    have hFold :
        (∏ p ∈ ({u} : Finset ℕ), (p + 1)) ∣ 2 * 2 ^ m * 11 ^ e * D * (∏ p ∈ S₀, p) :=
      core45_large_successor_product_dvd_of_double_fold (L := {u})
        h hS hm4 he4 hb hCore (Finset.singleton_subset_iff.mpr huG) hOff
    have hDiv : u + 1 ∣ (2 : ℕ) ^ (m + 1) * 11 ^ e * K := by
      rw [pow_succ, Nat.mul_comm (2 ^ m) 2]
      simpa only [K, Finset.prod_singleton, Nat.mul_assoc] using hFold
    have hDivSmall : u + 1 ∣ (2 : ℕ) ^ 1 * 11 ^ (k - 1) * K :=
      divisor_strip_seed_powers (by positivity) hK hDiv
        (by simpa only [Nat.factorization_def _ Nat.prime_two, huWeight] using (le_rfl : (1 : ℕ) ≤ 1))
        (by rw [Nat.factorization_def _ (by decide : Nat.Prime 11)]; omega)
    have hUSmall : u + 1 ≤ 2 * L * K :=
      Nat.le_of_dvd (by positivity) (by simpa only [pow_one, L] using hDivSmall)
    have hFSmall : f ≤ 10 * L * (10 ^ 194 * M) := calc
      _ = u * d := hf
      _ ≤ (u + 1) * (5 * (∏ p ∈ S ∩ Q, p)) := Nat.mul_le_mul (Nat.le_succ u) hdLe
      _ ≤ (2 * L * K) * (5 * (∏ p ∈ S ∩ Q, p)) := Nat.mul_le_mul_right _ hUSmall
      _ = 10 * L * (D * ((∏ p ∈ S ∩ Q, p) * (∏ p ∈ S₀, p))) := by
        dsimp only [K]
        rw [show (10 : ℕ) = 2 * 5 by decide]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hD hDProd)
    exact hSize.not_ge hFSmall
  have hSum : f + d = (u + 1) * d := by rw [hf, Nat.add_mul, one_mul]
  apply hResidue
  rw [hSum]
  exact ((Nat.pow_dvd_pow 11 hU11).trans pow_padicValNat_dvd).trans (dvd_mul_right _ _)

private theorem binary_index_le_of_single_factor_checks {n b M k limit : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hM : M ≤ 10 ^ 442)
    (hChecks :
      let s := padicValNat 2 n / 2
      let L := 10 * 11 ^ (k - 1) * (10 ^ 194 * M)
      limit < s → L < sophieMinus s ∧ L < sophiePlus s ∧
        ∀ d : ℕ, 0 < d → d ≤ 5 * M →
          (¬ 11 ^ k ∣ sophieMinus s + d) ∧ (¬ 11 ^ k ∣ sophiePlus s + d)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ S, p) ≤ M → padicValNat 2 n / 2 ≤ limit := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  change T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ S, p) ≤ M → padicValNat 2 n / 2 ≤ limit
  intro hCount hG hSmall
  by_contra! hHi
  have hBinaryLarge : M < (∏ p ∈ S ∩ Q, p) :=
    core45_small_binary_support_gt_of_sophie_checks (A := M)
      h hS hm4 he4 hb hCore hM (hChecks hHi) hCount hG hSmall
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _ : S ⊆ T).trans Finset.sdiff_subset
  have hBinaryLe : (∏ p ∈ S ∩ Q, p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le (Finset.inter_subset_left : S ∩ Q ⊆ S)
      (fun p _ => Nat.zero_le p) (fun p hp _ => (hP p (hSP hp)).1.pos)).trans hSmall
  exact hBinaryLarge.not_ge hBinaryLe

/-- With neither close prime present, the five-large window has the
stronger binary and eleven ceilings from a single Sophie factor. -/
theorem core45_far_five_large_single_sophie_valuation_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n ≤ 6778 ∧ n.factorization 11 ≤ 15722 := by
  dsimp only
  intro hCount hG
  have hPair := core45_far_five_large_half_index_pair_mem h hS hm4 he4 hb hCore hAbsent hCount hG
  rw [farFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
  obtain ⟨_, _, _, _, hSmall⟩ :=
    core45_far_small_product_bounds h hS hm4 he4 hb hCore hAbsent hCount
  have hs := binary_index_le_of_single_factor_checks (M := 10 ^ 421) (k := 408) (limit := 3389)
    h hS hm4 he4 hb hCore (by decide +kernel) (far_high_sophie_index_check hPair.1.1)
    hCount hG hSmall
  have hEleven := hPair.2.2
  omega

/-- The close profiles obey corresponding ceilings, using their small
exterior product and the higher modulus. -/
theorem core45_near_five_large_single_sophie_valuation_bounds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n ≤ 7066 ∧ n.factorization 11 ≤ 16364 := by
  dsimp only
  intro hCount hG
  have hPair := core45_near_five_large_half_index_pair_mem h hS hm4 he4 hb hCore hc hcD hCount hG
  rw [nearFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
  have hSmall := core45_near_small_exterior_product_le_442 h hS hm4 he4 hb hCore hc hcD hCount
  have hs := binary_index_le_of_single_factor_checks (M := 10 ^ 442) (k := 432) (limit := 3533)
    h hS hm4 he4 hb hCore le_rfl (near_high_sophie_index_check hPair.1.1) hCount hG hSmall
  have hEleven := hPair.2.2
  omega

/-- The corrected five-large bounds cover both cores and both choices
of close support. -/
theorem core45_five_large_single_sophie_valuation_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n ≤ 7066 ∧ n.factorization 11 ≤ 16364 := by
  dsimp only
  intro hCount hG
  by_cases hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n
  · obtain ⟨hm, he⟩ := core45_far_five_large_single_sophie_valuation_bounds
      h hS hm4 he4 hb hCore hAbsent hCount hG
    exact ⟨hm.trans (by decide), he.trans (by decide)⟩
  · push Not at hAbsent
    obtain ⟨c, hc, hcD⟩ := hAbsent
    exact core45_near_five_large_single_sophie_valuation_bounds h hS hm4 he4 hb hCore hc hcD hCount hG

/-- The remaining binary half-index belongs to the explicit finite
catalog for the actual close-prime profile. -/
theorem core45_single_sophie_binary_catalog_mem {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let s := padicValNat 2 n / 2
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → s ∈ farSingleSophieBinaryIndices) ∧
        ∀ c ∈ closePrimes, c ∣ n → s ∈ nearSingleSophieBinaryIndices := by
  dsimp only
  intro hCount hG
  constructor
  · intro hAbsent
    have hPair := core45_far_five_large_half_index_pair_mem h hS hm4 he4 hb hCore hAbsent hCount hG
    rw [farFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
    have hm := (core45_far_five_large_single_sophie_valuation_bounds
      h hS hm4 he4 hb hCore hAbsent hCount hG).1
    rw [farSingleSophieBinaryIndices, Finset.mem_filter]
    exact ⟨hPair.1.1, by omega⟩
  · intro c hc hcD
    have hPair := core45_near_five_large_half_index_pair_mem h hS hm4 he4 hb hCore hc hcD hCount hG
    rw [nearFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
    have hm := (core45_near_five_large_single_sophie_valuation_bounds
      h hS hm4 he4 hb hCore hc hcD hCount hG).1
    rw [nearSingleSophieBinaryIndices, Finset.mem_filter]
    exact ⟨hPair.1.1, by omega⟩

#print axioms core45_small_binary_support_gt_of_sophie_checks
#print axioms core45_single_sophie_binary_catalog_mem
#print axioms core45_far_five_large_single_sophie_valuation_bounds
#print axioms core45_near_five_large_single_sophie_valuation_bounds
#print axioms core45_five_large_single_sophie_valuation_bounds

end OMA.Erdos1052Z11SingleSophieValuationBounds
