import Erdos1052Z11TwoBinaryBlockCofactor
import Erdos1052Z11Core45SixLargeTwoNonseedLinks
import Erdos1052Z11ThreeSophieExponents
import Erdos1052Z11BinarySuccessorFreeSupport
import Erdos1052Z11SophieBudgetFromSupports
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoBinaryFreeBlockBudgetAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11TwoBinaryBlockCofactor (two_binary_block_cofactor)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks (core45_six_large_two_nonseed_links)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SophieSourceBudget
  (block exteriorFloor normalized_blocks_at_three_exponents core45_binary_successor_free_support)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private ordinary_product_budget from Erdos1052Z11SophieBudgetFromSupports

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 1500

/-- The normalized block at the binary factor without a large successor
divisor has a small cofactor. The disjoint successor support bounds that
block times any small binary factor outside its cofactor. -/
theorem core45_two_binary_free_block_budget_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 ∨ padicValNat 2 n = 7522) :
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
      ∃ (negative : Bool) (q s a : ℕ),
        let I := L.filter (fun p => p ∣ s)
        block m negative = q * s ∧ (∏ p ∈ I, p) = s ∧ (L \ I).Nonempty ∧ 11 ^ a ∣ q + 1 ∧
          ∀ t ∈ L \ I, exteriorFloor ≤ t ∧
            block m negative * t < 2 * (∏ p ∈ free b, p) * (∏ p ∈ S, p) * 11 ^ a := by
  intro P T S G m e X L B N hCount hG hB hN
  let Y := (1 + 11 ^ e) / 122
  let J := S.filter (fun p => p ∣ Y)
  obtain ⟨p, hpB, _, _, _, _, _, _, q, hqB, _, _, _, _, _, hBSet, _, _,
    _, _, _, _, _, _, _, _, hNoQ, _, _⟩ :=
    core45_six_large_two_nonseed_links h hS hm4 he4 hb hCore hCount hG hB hN
  change p ∈ B at hpB
  change q ∈ B at hqB
  change B = {p, q} at hBSet
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hFloor (p : ℕ) (hp : p ∈ T) : exteriorFloor ≤ p :=
    (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP p (Finset.mem_sdiff.mp hp).1
      (Finset.mem_sdiff.mp hp).2).1
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hUnion : S ∪ G = T := by
    ext q
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hSProd := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hLarge : (10 : ℕ) ^ 503 ≤ 10 ^ 799 := by decide +kernel
  obtain ⟨hBlocks, hPlus, hMinus, hCompPlus, hCompMinus⟩ :=
    normalized_blocks_at_three_exponents hmCases
  change block m false * block m true = X at hBlocks
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change Nat.Coprime X Y at hCoprime
  have hDvdBlock : block m false * block m true ∣ ∏ p ∈ T, p :=
    hBlocks.symm ▸ (dvd_mul_right X Y).trans hXY
  have hPair : G.filter (fun p => p ∣ block m false * block m true) = {p, q} := by
    rw [hBlocks]
    exact hBSet
  obtain ⟨A, D, s, hOrientation, hpA, hD, hsDvd⟩ := two_binary_block_cofactor hPrimeT hUnion
    (hSProd.trans_lt (hLarge.trans_lt hPlus)) (hSProd.trans_lt (hLarge.trans_lt hMinus))
    hDvdBlock hPair
  have hProduct : A * D = X := by
    rcases hOrientation with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · rw [ha, hd, hBlocks]
    · rw [ha, hd, Nat.mul_comm, hBlocks]
  have hBothDvd : A * D ∣ ∏ p ∈ T, p := hProduct.symm ▸ (dvd_mul_right X Y).trans hXY
  have hBlockCoprime := coprime_of_mul_dvd_prime_product hPrimeT hBothDvd
  have hPlusPos := (Nat.zero_le _).trans_lt hPlus
  have hMinusPos := (Nat.zero_le _).trans_lt hMinus
  have hAInfo : 0 < A ∧ ¬ A.Prime := by
    rcases hOrientation with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [ha]
      exact ⟨hPlusPos, hCompPlus⟩
    · rw [ha]
      exact ⟨hMinusPos, hCompMinus⟩
  obtain ⟨negative, hBlock, hDPos⟩ :
      ∃ negative : Bool, block m negative = q * s ∧ 0 < D := by
    rcases hOrientation with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact ⟨true, hd.symm.trans hD, hd.symm ▸ hMinusPos⟩
    · exact ⟨false, hd.symm.trans hD, hd.symm ▸ hPlusPos⟩
  have hsPos : 0 < s := Nat.pos_of_mul_pos_left (hD ▸ hDPos)
  have hADvd : A ∣ ∏ p ∈ T, p := (dvd_mul_right A D).trans hBothDvd
  have hDvdA : A ∣ X := hProduct ▸ dvd_mul_right A D
  rw [hBlocks] at hsDvd
  change s ∣ ∏ p ∈ L, p at hsDvd
  let I := L.filter (fun p => p ∣ s)
  have hIProd : (∏ p ∈ I, p) = s := prime_divisor_filter_product_eq
    (fun p hp => hPrimeT p (hST (Finset.mem_of_mem_filter _ hp))) hsDvd
  obtain ⟨c, hC⟩ := hpA
  have hcPos : 0 < c := Nat.pos_of_mul_pos_left (hC ▸ hAInfo.1)
  have hpPrime : p.Prime := hPrimeT p (Finset.mem_of_mem_filter _
    (Finset.mem_of_mem_filter _ hpB))
  have hcLarge : 1 < c := by
    by_contra! hc
    have hcOne : c = 1 := by omega
    rw [hcOne, Nat.mul_one] at hC
    exact hAInfo.2 (hC.symm ▸ hpPrime)
  have hCDvdA : c ∣ A := hC.symm ▸ dvd_mul_left c p
  let K := T.filter (fun t => t ∣ c)
  have hKProd : (∏ t ∈ K, t) = c :=
    prime_divisor_filter_product_eq hPrimeT (hCDvdA.trans hADvd)
  have hKNonempty : K.Nonempty := by
    by_contra! hEmpty
    rw [hEmpty, Finset.prod_empty] at hKProd
    omega
  obtain ⟨t, htK⟩ := hKNonempty
  obtain ⟨htT, htC⟩ := Finset.mem_filter.mp htK
  have htA := htC.trans hCDvdA
  have htX := htA.trans hDvdA
  have htPrime := hPrimeT t htT
  have not_both (htD : t ∣ D) : False := by
    have hOne := Nat.dvd_gcd htA htD
    rw [hBlockCoprime.gcd_eq_one] at hOne
    exact htPrime.ne_one (Nat.dvd_one.mp hOne)
  have htNotG : t ∉ G := by
    intro htG
    have htB : t ∈ B := Finset.mem_filter.mpr ⟨htG, htX⟩
    rw [hBSet] at htB
    rcases Finset.mem_insert.mp htB with hp | hq
    · have hPCoprime : Nat.Coprime p c := coprime_of_mul_dvd_prime_product hPrimeT (hC ▸ hADvd)
      have hOne := Nat.dvd_gcd (hp.symm ▸ dvd_refl p : t ∣ p) htC
      rw [hPCoprime.gcd_eq_one] at hOne
      exact htPrime.ne_one (Nat.dvd_one.mp hOne)
    · have htq : t = q := Finset.mem_singleton.mp hq
      exact not_both (htq.symm ▸ (hD.symm ▸ dvd_mul_right q s))
  have htS : t ∈ S := (Finset.mem_union.mp (hUnion.symm ▸ htT : t ∈ S ∪ G)).resolve_right htNotG
  have htL : t ∈ L := Finset.mem_filter.mpr ⟨htS, htX⟩
  have hRest : (L \ I).Nonempty := by
    refine ⟨t, Finset.mem_sdiff.mpr ⟨htL, ?_⟩⟩
    intro htI
    exact not_both ((Finset.mem_filter.mp htI).2.trans (hD.symm ▸ dvd_mul_left s q))
  have hNo : ∀ u ∈ G, ¬ u ∣ q + 1 := hNoQ
  obtain ⟨a, R, hR, hSuccessor⟩ := core45_binary_successor_free_support h hS hm4 he4 hb hCore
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
  have haDvd : (11 : ℕ) ^ a ∣ q + 1 := by
    rw [hSuccessor]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  refine ⟨negative, q, s, a, hBlock, hIProd, hRest, haDvd, ?_⟩
  intro u hu
  obtain ⟨huL, huI⟩ := Finset.mem_sdiff.mp hu
  have huT := hST (Finset.mem_of_mem_filter _ huL)
  refine ⟨hFloor u huT, ?_⟩
  have hIErase : I ⊆ L.erase u := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun heq => huI (heq ▸ hx), Finset.mem_of_mem_filter _ hx⟩
  have hSU : s * u ≤ ∏ x ∈ L, x := calc
    _ = (∏ x ∈ I, x) * u := by rw [hIProd]
    _ ≤ (∏ x ∈ L.erase u, x) * u := Nat.mul_le_mul_right _
      (Finset.prod_le_prod_of_subset_of_one_le' hIErase
        (fun x hx _ => (hPrimeT x (hST (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_erase hx)))).pos))
    _ = _ := (Nat.mul_comm _ _).trans (Finset.mul_prod_erase L (fun x => x) huL)
  let Dfree := ∏ x ∈ free b, x
  let Rprod := ∏ x ∈ R, x
  have hRS : Rprod * (s * u) ≤ Dfree * ∏ x ∈ S, x := calc
    _ ≤ Rprod * (∏ x ∈ L, x) := Nat.mul_le_mul_left _ hSU
    _ ≤ Rprod * (∏ x ∈ L, x) * ∏ x ∈ J, x := Nat.le_mul_of_pos_right _ hJPos
    _ ≤ _ := hOrd
  calc
    _ = q * (s * u) := by rw [hBlock, Nat.mul_assoc]
    _ < (q + 1) * (s * u) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
      (Nat.mul_pos hsPos (hPrimeT u huT).pos)
    _ = (2 * 11 ^ a) * (Rprod * (s * u)) := by rw [hSuccessor, Nat.mul_assoc]
    _ ≤ (2 * 11 ^ a) * (Dfree * ∏ x ∈ S, x) := Nat.mul_le_mul_left _ hRS
    _ = _ := by dsimp only [Dfree]; ac_rfl

#print axioms core45_two_binary_free_block_budget_at_twenty

end OMA.Erdos1052Z11TwoBinaryFreeBlockBudgetAtTwenty
