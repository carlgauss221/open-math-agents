import Erdos1052Z11TwoBinaryBlockCofactor
import Erdos1052Z11Core45SixLargeTwoNonseedLinks
import Erdos1052Z11ThreeSophieExponents
import Erdos1052Z11BinarySuccessorFreeSupport
import Erdos1052Z11SophieBudgetFromSupports
import Erdos1052Z11SophieNoLinkArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoBinaryExclude7522OfSmallSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11TwoBinaryBlockCofactor (two_binary_block_cofactor)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks (core45_six_large_two_nonseed_links)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SophieSourceBudget
  (block exteriorFloor normalized_blocks_at_three_exponents
    core45_binary_successor_free_support core45_free_product_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private ordinary_product_budget from Erdos1052Z11SophieBudgetFromSupports
open private one_large_at_7522_impossible from Erdos1052Z11SophieNoLinkArithmetic

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1500

/-- The binary factor without a large successor divisor excludes exponent
7522 when the small binary support has at most five primes. -/
theorem core45_two_binary_ne_7522_of_at_most_five_small {n b : ℕ}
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
    let X := (2 ^ m + 1) / 5
    let L := S.filter (fun p => p ∣ X)
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → N.card = 2 →
      L.card ≤ 5 → m ≠ 7522 := by
  intro P T S G m e X L B N hCount hG hB hN hLCard hm
  let Y := (1 + 11 ^ e) / 122
  let J := S.filter (fun p => p ∣ Y)
  obtain ⟨p, _, _, _, _, _, _, _, q, hqB, _, _, _, _, _, hBSet, _, _,
    _, _, _, _, _, _, _, _, hNoQ, _, _⟩ :=
    core45_six_large_two_nonseed_links h hS hm4 he4 hb hCore hCount hG hB hN
  change q ∈ B at hqB
  change B = {p, q} at hBSet
  obtain ⟨hP, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hUnion : S ∪ G = T := by
    ext q
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hSProd := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hLarge : (10 : ℕ) ^ 503 ≤ 10 ^ 799 := by decide +kernel
  obtain ⟨hBlocks, hPlus, hMinus, _, _⟩ := normalized_blocks_at_three_exponents
    (m := m) (Or.inr (Or.inr hm))
  change block m false * block m true = X at hBlocks
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change Nat.Coprime X Y at hCoprime
  have hDvdBlock : block m false * block m true ∣ ∏ p ∈ T, p :=
    hBlocks.symm ▸ (dvd_mul_right X Y).trans hXY
  have hPair : G.filter (fun p => p ∣ block m false * block m true) = {p, q} := by
    rw [hBlocks]
    exact hBSet
  obtain ⟨A, D, s, hOrientation, _, hD, hsDvd⟩ := two_binary_block_cofactor hPrimeT hUnion
    (hSProd.trans_lt (hLarge.trans_lt hPlus)) (hSProd.trans_lt (hLarge.trans_lt hMinus))
    hDvdBlock hPair
  obtain ⟨negative, hBlock, hBlockBig⟩ :
      ∃ negative : Bool, block m negative = q * s ∧ 0 < block m negative := by
    rcases hOrientation with ⟨_, hEq⟩ | ⟨_, hEq⟩
    · exact ⟨true, hEq.symm.trans hD, (Nat.zero_le _).trans_lt hMinus⟩
    · exact ⟨false, hEq.symm.trans hD, (Nat.zero_le _).trans_lt hPlus⟩
  have hsPos : 0 < s := by
    rw [hBlock] at hBlockBig
    exact Nat.pos_of_mul_pos_left hBlockBig
  rw [hBlocks] at hsDvd
  change s ∣ ∏ p ∈ L, p at hsDvd
  have hLPos : 0 < ∏ p ∈ L, p := Finset.prod_pos fun p hp =>
    (hPrimeT p (hST (Finset.mem_of_mem_filter _ hp))).pos
  have hsLe : s ≤ ∏ p ∈ L, p := Nat.le_of_dvd hLPos hsDvd
  have hsCap : s ≤ 10 ^ 225 := calc
    _ ≤ ∏ p ∈ L, p := hsLe
    _ ≤ ∏ _p ∈ L, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _p hp =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)).2
    _ = 10 ^ (45 * L.card) := by rw [Finset.prod_const, pow_mul]
    _ ≤ 10 ^ 225 := Nat.pow_le_pow_right (by decide) (by omega)
  have hNo : ∀ u ∈ G, ¬ u ∣ q + 1 := hNoQ
  obtain ⟨a, R, hR, hSuccessor⟩ :=
    core45_binary_successor_free_support h hS hm4 he4 hb hCore
      (Finset.mem_filter.mp hqB).1 (Finset.mem_filter.mp hqB).2 hNo
  change R ⊆ free b ∪ (S \ (L ∪ J)) at hR
  have hFree := (free_data b hb).1
  have hSP : S ⊆ P := hST.trans Finset.sdiff_subset
  have hFreeS : Disjoint (free b) S := by
    refine Finset.disjoint_left.mpr fun x hxF hxS => ?_
    exact (Finset.mem_sdiff.mp (hST hxS)).2 (hFree hxF)
  have hFSP : free b ∪ S ⊆ P := Finset.union_subset (hFree.trans hCP) hSP
  have hOrdPos (x : ℕ) (hx : x ∈ free b ∪ S) : 0 < x := (hP x (hFSP hx)).1.pos
  have hLJ : Disjoint L J := by
    refine Finset.disjoint_left.mpr fun x hxL hxJ => ?_
    obtain ⟨hxS, hxX⟩ := Finset.mem_filter.mp hxL
    have hxY := (Finset.mem_filter.mp hxJ).2
    have hOne := Nat.dvd_gcd hxX hxY
    rw [hCoprime.gcd_eq_one] at hOne
    exact (hPrimeT x (hST hxS)).ne_one (Nat.dvd_one.mp hOne)
  have hOrd := ordinary_product_budget hOrdPos hFreeS
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hLJ hR
  have hJPos : 0 < ∏ x ∈ J, x := Finset.prod_pos fun x hx =>
    (hPrimeT x (hST (Finset.mem_of_mem_filter _ hx))).pos
  let Dfree := ∏ x ∈ free b, x
  let Rprod := ∏ x ∈ R, x
  have hRS : Rprod * s ≤ Dfree * 10 ^ 503 := calc
    _ ≤ Rprod * (∏ x ∈ L, x) := Nat.mul_le_mul_left _ hsLe
    _ ≤ Rprod * (∏ x ∈ L, x) * ∏ x ∈ J, x := Nat.le_mul_of_pos_right _ hJPos
    _ ≤ Dfree * ∏ x ∈ S, x := hOrd
    _ ≤ _ := Nat.mul_le_mul_left _ hSProd
  have haDvd : (11 : ℕ) ^ a ∣ q + 1 := by
    rw [hSuccessor]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hSingle : block m negative < 2 * Dfree * 10 ^ 503 * 11 ^ a := calc
    _ = q * s := hBlock
    _ < (q + 1) * s := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hsPos
    _ = (2 * 11 ^ a) * (Rprod * s) := by rw [hSuccessor, Nat.mul_assoc]
    _ ≤ (2 * 11 ^ a) * (Dfree * 10 ^ 503) := Nat.mul_le_mul_left _ hRS
    _ = _ := by ac_rfl
  rw [hm] at hBlock hSingle
  exact one_large_at_7522_impossible (k := 0) negative (core45_free_product_le b hb) le_rfl
    hsCap hBlock haDvd (by simpa only [Nat.pow_zero, Nat.mul_one] using hSingle)

#print axioms core45_two_binary_ne_7522_of_at_most_five_small

end OMA.Erdos1052Z11TwoBinaryExclude7522OfSmallSupport
