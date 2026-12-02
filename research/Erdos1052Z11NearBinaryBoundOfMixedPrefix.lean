import Erdos1052Z11TwoLargeNonbinaryFromBudget
import Erdos1052Z11NearEighteenSeedSupport
import Erdos1052Z11MixedDenominatorGap
import Erdos1052Z11TwoAnchorPrimes
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearBinaryBoundOfMixedPrefix

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11TwoLargeNonbinaryFromBudget (two_large_nonbinary_of_budget_count)
open OMA.Erdos1052Z11NearEighteenTenSmall (core45_near_eighteen_large_and_small)
open OMA.Erdos1052Z11NearEighteenSeedSupport (core45_near_support_and_binary_budget_at_eighteen)
open OMA.Erdos1052Z11MixedDenominatorGap
  (mixed_denominator_prefix_den_le mixed_denominator_correction_has_small)
open OMA.Erdos1052Z11TwoAnchorPrimes (two_anchor_primes)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private W weight_one from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 17000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 56000

def nearDenominatorBase : ℕ := 1023 * 10 ^ 504

/-- A bounded mixed prefix and two large nonbinary primes leave
two places for the binary seed blocks, with the nonseed weight budget
determining how large the binary exponent can be. -/
theorem core45_binary_lt_of_mixed_denominator_prefix {n b M scale K offset cut d count : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Q := ∏ p ∈ C ∪ S, W p
    let D := insert (2 ^ m) (insert (11 ^ e) G)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    N.card ≤ count → N.Nonempty →
    m ≤ offset + ∑ p ∈ N, padicValNat 2 (p + 1) →
    (∏ p ∈ S, p) ≤ M →
    (D.card = d + 5 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ Q ∧ 1022 * Q.den < scale ∧ Q * ∏ p ∈ D, W p = 2) →
    (∃ U ⊆ D, U.card = d ∧ (∀ p ∈ U, p < scale ^ (2 ^ (d - 1))) ∧
      (∏ p ∈ U, p) ≤ scale ^ (2 ^ d - 1)) →
    scale ^ (2 ^ d) + 1 < 2 ^ (K + 1) → offset + count * K < cut →
    offset + (count - 1) * K + (cut / 4 + 6) ≤ cut → K < cut → 5006 ≤ cut →
    5 * (M * scale ^ (2 ^ d - 1) * scale ^ (2 ^ d)) < 2 ^ (2 * (cut / 4)) → m < cut := by
  intro P C T S G m e Q D N hNCard hNNE hBudget hSProd hModel hPrefix
    hLargePow hMass hHeavy hKCut hCutLo hBlockPow
  let L₀ := scale
  let L := L₀ ^ (2 ^ d)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change m % 4 = 2 at hm4
  by_contra! hm
  obtain ⟨hDCard, hDPos, hQPos, hQScale, hQBalance⟩ := hModel
  have hScalePos : 0 < L₀ := (Nat.zero_le _).trans_lt hQScale
  have hLPos : 0 < L := Nat.pow_pos hScalePos
  obtain ⟨U,hUD,hUCard,hUCut,hUProd⟩ := hPrefix
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (hGT hp)
  have hSplit : S ∪ G = T := by
    ext p
    simp only [S,G,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun h => (le_or_gt p (10 ^ 45)).elim (fun hp => Or.inl ⟨h,hp⟩) (fun hp => Or.inr ⟨h,hp⟩)⟩
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hpS hpG =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hLight (p : ℕ) (hp : p ≤ L) : padicValNat 2 (p + 1) ≤ K :=
    binary_weight_le_of_bound (Nat.lt_succ_of_le hp) hLargePow
  obtain ⟨R,hRG,hRCard,hRBig,hRNotB⟩ := two_large_nonbinary_of_budget_count
    (count := count) (K := K) (L := L) hm4 (by omega) (Finset.filter_subset _ _) hNCard hNNE
    hBudget hLight (by omega) (by omega) hPrimeG (fun _ hp => (Finset.mem_filter.mp hp).2.1)
    (fun _ hp => core45_large_nonseed_has_successor_supplier h hS hb hCore hp)
  have hTwoG : (2 : ℕ) ^ m ∉ G := by
    intro hp
    have hExp := ((Nat.Prime.pow_eq_iff (a := 2) (k := m) (hPrimeG _ hp)).mp rfl).2
    omega
  have hGD : G ⊆ D := fun p hp => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  have hDTwo : (2 : ℕ) ^ m ∈ D := Finset.mem_insert_self _ _
  have hEarlier : L₀ ^ (2 ^ (d - 1)) ≤ L :=
    Nat.pow_le_pow_right hScalePos (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le d 1))
  have hTwoBig : L < (2 : ℕ) ^ m :=
    ((Nat.lt_succ_self L).trans hLargePow).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hTwoTail : 2 ^ m ∈ D \ U := Finset.mem_sdiff.mpr
    ⟨hDTwo, fun hp => hTwoBig.not_ge ((hUCut _ hp).le.trans hEarlier)⟩
  have hDTailCard : (D \ U).card = 5 := by
    rw [Finset.card_sdiff_of_subset hUD,hDCard,hUCard]
    omega
  let V := S ∪ (U ∩ G)
  have hVT : V ⊆ T := Finset.union_subset hST (Finset.inter_subset_right.trans hGT)
  have hVProd : (∏ p ∈ V, p) ≤ M * L₀ ^ (2 ^ d - 1) := by
    rw [Finset.prod_union (hSG.mono_right Finset.inter_subset_right)]
    exact Nat.mul_le_mul hSProd
      ((Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_left
        (fun p hp _ => hDPos p (hUD hp))).trans hUProd)
  have hRestEq : T \ V = G \ U := by
    ext p
    rw [← hSplit]
    change (p ∈ (S ∪ G) \ (S ∪ (U ∩ G))) ↔ p ∈ G \ U
    constructor
    · intro hp
      obtain ⟨hpSG, hpV⟩ := Finset.mem_sdiff.mp hp
      have hpG := (Finset.mem_union.mp hpSG).resolve_left fun hpS => hpV (Finset.mem_union_left _ hpS)
      exact Finset.mem_sdiff.mpr ⟨hpG, fun hpU => hpV
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hpU, hpG⟩))⟩
    · intro hp
      obtain ⟨hpG, hpU⟩ := Finset.mem_sdiff.mp hp
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hpG, fun hpV => ?_⟩
      exact (Finset.mem_union.mp hpV).elim (fun hpS => Finset.disjoint_left.mp hSG hpS hpG)
        (fun hpUG => hpU (Finset.mem_inter.mp hpUG).1)
  have hRestSub : G \ U ⊆ (D \ U).erase (2 ^ m) := by
    intro p hp
    obtain ⟨hpG,hpU⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_erase.mpr ⟨fun hEq => hTwoG (hEq ▸ hpG),
      Finset.mem_sdiff.mpr ⟨hGD hpG,hpU⟩⟩
  have hRestCard : (G \ U).card ≤ 4 := by
    have hCard := Finset.card_le_card hRestSub
    rw [Finset.card_erase_of_mem hTwoTail,hDTailCard] at hCard
    omega
  have hRRest : R ⊆ G \ U := fun p hp => Finset.mem_sdiff.mpr
    ⟨hRG hp, fun hpU => (hRBig p hp).not_ge ((hUCut p hpU).le.trans hEarlier)⟩
  have hSlot : ((T \ V) \ R).card ≤ 2 := by
    rw [hRestEq,Finset.card_sdiff_of_subset hRRest,hRCard]
    omega
  obtain ⟨A,J,hBlocks,hALo,hJLo,_,_⟩ := binary_quotient_two_factor_bounds hm4 (by omega)
  change X = A * J at hBlocks
  have hXY : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hAB : A * J ∣ ∏ p ∈ T, p := hBlocks ▸ (dvd_mul_right X Y).trans hXY
  have hNoR (p : ℕ) (hp : p ∈ R) : ¬ p ∣ A * J := by
    rw [← hBlocks]
    have h5 : 5 < p := (by decide : (5 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp (hRG hp)).2
    exact fun hd => hRNotB p hp ((binary_normalized_dvd_iff hm4 (hPrimeG p (hRG hp)) h5).mp hd)
  have hBlock {J : ℕ} (hJ : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * J) :
      M * L₀ ^ (2 ^ d - 1) * L ^ 1 < J := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5)
    simp only [pow_one]
    exact (hBlockPow.trans_le (Nat.pow_le_pow_right (by decide) (by omega))).trans_le hJ
  obtain ⟨H,hH,hHCard,hHBig⟩ := two_anchor_primes (K := 1) hPrimeT hVT hAB hNoR
    hSlot hVProd hLPos (hBlock hALo) (hBlock hJLo)
  rw [hRestEq] at hH
  have hRH : Disjoint R H := Finset.disjoint_left.mpr fun p hpR hpH =>
    (Finset.mem_sdiff.mp (hH hpH)).2 hpR
  have hRHTail : R ∪ H ⊆ G \ U := Finset.union_subset hRRest (hH.trans Finset.sdiff_subset)
  have hRemain : insert (2 ^ m) (R ∪ H) = D \ U := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hTwoTail
        (hRHTail.trans (fun p hp => Finset.mem_of_mem_erase (hRestSub hp)))
    · rw [hDTailCard,Finset.card_insert_of_notMem
        (show 2 ^ m ∉ R ∪ H from fun hp => hTwoG (Finset.mem_sdiff.mp (hRHTail hp)).1),
        Finset.card_union_of_disjoint hRH,hRCard,hHCard]
  have hFloor (p : ℕ) (hp : p ∈ D \ U) : L ≤ p := by
    rw [← hRemain] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hTwoBig.le
    · exact (Finset.mem_union.mp hp).elim (fun h => (hRBig p h).le) (fun h => (hHBig p h).le)
  let Q' := Q * ∏ p ∈ U, W p
  have hQ' : 0 ≤ Q' := mul_nonneg hQPos (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p))
  have hQ'Den : Q'.den ≤ Q.den * L₀ ^ (2 ^ d - 1) :=
    (mixed_denominator_prefix_den_le (R := Q) (fun p hp => hDPos p (hUD hp))).trans
      (Nat.mul_le_mul_left Q.den hUProd)
  have hScale : 1022 * Q'.den < L := calc
    _ ≤ 1022 * (Q.den * L₀ ^ (2 ^ d - 1)) := Nat.mul_le_mul_left _ hQ'Den
    _ = (1022 * Q.den) * L₀ ^ (2 ^ d - 1) := (mul_assoc ..).symm
    _ < L₀ * L₀ ^ (2 ^ d - 1) := Nat.mul_lt_mul_of_pos_right hQScale (Nat.pow_pos hScalePos)
    _ = L := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow d 2 Nat.zero_lt_two)]
  have hQ'Balance : Q' * ∏ p ∈ D \ U, W p = 2 := by
    dsimp only [Q']
    rw [mul_assoc,mul_comm (∏ p ∈ U, W p),Finset.prod_sdiff hUD]
    exact hQBalance
  obtain ⟨p,hp,hpSmall⟩ := mixed_denominator_correction_has_small
    (Finset.card_pos.mp (by omega : 0 < (D \ U).card))
    (by omega : (D \ U).card ≤ 9) (fun p hp => hDPos p (Finset.mem_sdiff.mp hp).1) hQ'
    hScale hQ'Balance
  exact hpSmall.not_ge (hFloor p hp)

/-- Four bounded denominators and two large nonbinary primes leave
at most two places for the two binary seed blocks. -/
theorem core45_binary_lt_of_four_mixed_denominators {n b M scale K offset cut : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Q := ∏ p ∈ C ∪ S, W p
    let D := insert (2 ^ m) (insert (11 ^ e) G)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    N.card ≤ 4 → N.Nonempty →
    m ≤ offset + ∑ p ∈ N, padicValNat 2 (p + 1) →
    (∏ p ∈ S, p) ≤ M →
    (D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ Q ∧ 1022 * Q.den < scale ∧ Q * ∏ p ∈ D, W p = 2) →
    (∃ U ⊆ D, U.card = 4 ∧ (∀ p ∈ U, p < scale ^ 8) ∧ (∏ p ∈ U, p) ≤ scale ^ 15) →
    scale ^ 16 + 1 < 2 ^ (K + 1) → offset + 4 * K < cut →
    offset + 3 * K + (cut / 4 + 6) ≤ cut → K < cut → 5006 ≤ cut →
    5 * (M * scale ^ 15 * scale ^ 16) < 2 ^ (2 * (cut / 4)) → m < cut := by
  exact core45_binary_lt_of_mixed_denominator_prefix (M := M) (scale := scale)
    (K := K) (offset := offset) (cut := cut) (d := 4) (count := 4) h hS hm4 he4 hb hCore

/-- A mixed prefix of four denominators and two large nonbinary primes
leave at most two places for the two binary seed blocks. -/
theorem core45_near_binary_lt_109634_of_mixed_prefix {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Q := ∏ p ∈ C ∪ S, W p
    let D := insert (2 ^ m) (insert (11 ^ e) G)
    T.card ≤ 18 → G.card = 7 →
    (D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ Q ∧ Q.den ≤ 10 ^ 504 ∧ Q * ∏ p ∈ D, W p = 2) →
    (∃ U ⊆ D, U.card = 4 ∧ (∀ p ∈ U, p < nearDenominatorBase ^ 8) ∧
      (∏ p ∈ U, p) ≤ nearDenominatorBase ^ 15) → m < 109634 := by
  intro P C T S G m e Q D hCount hG hModel hPrefix
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  obtain ⟨hDCard, hDPos, hQPos, hQDen, hQBalance⟩ := hModel
  obtain ⟨_, _, _, hSProd, _⟩ := core45_near_eighteen_large_and_small h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨_, _, _, _, _, _, hNEx, hNMax, _, _, hBudget, _, _⟩ :=
    core45_near_support_and_binary_budget_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change (∃ r ∈ N, 10 ^ 77 < r) at hNEx
  change N.card ≤ G.card - 3 at hNMax
  have hNCard : N.card ≤ 4 := by omega
  obtain ⟨r, hr, _⟩ := hNEx
  have hQScale : 1022 * Q.den < nearDenominatorBase :=
    (Nat.mul_le_mul_left 1022 hQDen).trans_lt (by decide +kernel)
  exact core45_binary_lt_of_four_mixed_denominators (M := 10 ^ 310)
    (scale := nearDenominatorBase) (K := 26948) (offset := 1374) (cut := 109634)
    h hS hm4 he4 hb hCore hNCard ⟨r, hr⟩ hBudget hSProd
    ⟨hDCard, hDPos, hQPos, hQScale, hQBalance⟩ hPrefix
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms core45_binary_lt_of_mixed_denominator_prefix
#print axioms core45_binary_lt_of_four_mixed_denominators
#print axioms core45_near_binary_lt_109634_of_mixed_prefix

end OMA.Erdos1052Z11NearBinaryBoundOfMixedPrefix
