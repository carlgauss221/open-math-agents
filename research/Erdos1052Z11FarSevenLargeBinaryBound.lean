import Erdos1052Z11MixedDenominatorGap
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11GeneralSupplierObstructions
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11TwoAnchorPrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSevenLargeBinaryBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11MixedDenominatorGap
  (exists_mixed_denominator_prefix mixed_denominator_prefix_den_le
    mixed_denominator_correction_has_small)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarEighteenDenominatorModel
  (core45_far_eleven_small_product core45_far_eighteen_denominator_model)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (large_seed_support_partition binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11GeneralSupplierObstructions (no_sophie_factor_supplier_of_relative_loss)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit
  (binary_quotient_two_factor_bounds binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11TwoAnchorPrimes (two_anchor_primes)
open private W weight_one from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound two_pow_dvd_of_binary_weight
  from Erdos1052Z11LargeNonseedAtFourteen
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

set_option exponentiation.threshold 54000
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

private theorem two_nonbinary_anchors_of_budget {m : ℕ} {G N : Finset ℕ}
    (hm : 104218 ≤ m) (hm4 : m % 4 = 2) (hNG : N ⊆ G)
    (hNCard : N.card ≤ 4) (hNPos : N.Nonempty)
    (hWeight : m ≤ 1303 + ∑ p ∈ N, padicValNat 2 (p + 1))
    (hPrime : ∀ p ∈ G, p.Prime) (hNBinary : ∀ p ∈ N, ¬ p ∣ 2 ^ m + 1)
    (hNext : ∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1) :
    ∃ R ⊆ G, R.card = 2 ∧ (∀ p ∈ R, 10 ^ 7712 < p) ∧
      (∀ p ∈ R, ¬ p ∣ 2 ^ m + 1) := by
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hSmall {p : ℕ} (hp : p ≤ 10 ^ 7712) : w p ≤ 25618 :=
    binary_weight_le_of_bound (Nat.lt_succ_of_le hp) (by decide +kernel)
  obtain ⟨r, hr, hMax⟩ := N.exists_max_image w hNPos
  have hrBig : 10 ^ 7712 < r := by
    by_contra! hrSmall
    have hSum : (∑ p ∈ N, w p) ≤ 4 * 25618 := calc
      _ ≤ ∑ _p ∈ N, 25618 := Finset.sum_le_sum fun p hp => (hMax p hp).trans (hSmall hrSmall)
      _ = N.card * 25618 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hNCard
    change m ≤ 1303 + ∑ p ∈ N, w p at hWeight
    omega
  have hPair : ∃ q ∈ G, r ≠ q ∧ 10 ^ 7712 < q ∧ ¬ q ∣ 2 ^ m + 1 := by
    by_cases hOther : ∃ q ∈ N.erase r, 10 ^ 7712 < q
    · obtain ⟨q, hq, hqBig⟩ := hOther
      have hqN := Finset.mem_of_mem_erase hq
      exact ⟨q, hNG hqN, (Finset.ne_of_mem_erase hq).symm, hqBig, hNBinary q hqN⟩
    have hRestCard : (N.erase r).card ≤ 3 := by
      rw [Finset.card_erase_of_mem hr]
      omega
    have hRest : (∑ p ∈ N.erase r, w p) ≤ 3 * 25618 := calc
      _ ≤ ∑ _p ∈ N.erase r, 25618 := Finset.sum_le_sum fun p hp =>
        hSmall (le_of_not_gt fun hpBig => hOther ⟨p, hp, hpBig⟩)
      _ = (N.erase r).card * 25618 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hRestCard
    change m ≤ 1303 + ∑ p ∈ N, w p at hWeight
    rw [← Finset.sum_erase_add N w hr] at hWeight
    have hrWeight : m / 2 - (m / 4 - 5) ≤ w r := by omega
    obtain ⟨q, hqG, hrq, hrDvd⟩ := hNext r hr
    obtain ⟨A, D, hFact, _, _, hA, hD, hModA, hModD⟩ :=
      binary_seed_two_factor_bounds_with_mod hm4 (by omega)
    have hPow : (2 : ℕ) ^ (m / 2 - (m / 4 - 5)) ∣ r + 1 :=
      two_pow_dvd_of_binary_weight hrWeight
    refine ⟨q, hqG, by omega, by omega, ?_⟩
    intro hqSeed
    rw [hFact] at hqSeed
    rcases (hPrime q hqG).dvd_mul.mp hqSeed with hqA | hqD
    · exact no_sophie_factor_supplier_of_relative_loss (by omega)
        (hPrime q hqG).pos (hPrime r (hNG hr)).pos hA hModA hqA hPow hrDvd
    · exact no_sophie_factor_supplier_of_relative_loss (by omega)
        (hPrime q hqG).pos (hPrime r (hNG hr)).pos hD hModD hqD hPow hrDvd
  obtain ⟨q, hqG, hrq, hqBig, hqB⟩ := hPair
  refine ⟨{r, q}, Finset.insert_subset (hNG hr) (Finset.singleton_subset_iff.mpr hqG),
    Finset.card_pair hrq, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hpr | hpq
    · simpa only [hpr] using hNBinary r hr
    · simpa only [hpq] using hqB

/-- Four small-denominator steps, followed by the two marked primes and the
two binary blocks, bound the binary exponent in the far seven-large case. -/
theorem core45_far_m_lt_104218_at_seven_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    T.card ≤ 18 → padicValNat 2 n < 104218 := by
  classical
  intro P C T hCount
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  obtain ⟨hTCard, hGCard, _, _, hSmallWeight⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change T.card = 18 at hTCard
  change G.card = 7 at hGCard
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change m < 104218
  by_contra! hm
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (hGT hp)
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hSplit : S ∪ G = T := by
    ext p
    simp only [S, G, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      exact (le_or_gt p (10 ^ 45)).elim (fun hLe => Or.inl ⟨hp, hLe⟩)
        (fun hGt => Or.inr ⟨hp, hGt⟩)
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun p hpS hpG =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hTCard.le
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change X.Coprime Y at hCoprime
  have heLo : 382 ≤ e := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    omega
  have hYLarge : 10 ^ 284 < Y := by
    dsimp only [Y]
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (122 : ℕ))).mpr
    have hComp : (10 ^ 284 + 1) * (122 : ℕ) ≤ 11 ^ 382 := by decide +kernel
    exact (hComp.trans (Nat.pow_le_pow_right (by decide) heLo)).trans (by omega)
  obtain ⟨y, hy, hyY⟩ := exists_factor_outside_prefix hST hPrimeT
    ((dvd_mul_left Y X).trans hXY) (hSProd.trans_lt hYLarge)
  have hTail : T \ S = G := by
    ext p
    simp only [S, G, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · exact fun ⟨hp, hOut⟩ => ⟨hp, lt_of_not_ge fun hLe => hOut ⟨hp, hLe⟩⟩
    · exact fun ⟨hp, hGt⟩ => ⟨hp, fun hIn => hGt.not_ge hIn.2⟩
  have hyE : y ∈ E := Finset.mem_filter.mpr ⟨hTail ▸ hy, hyY⟩
  have hEPos : 1 ≤ E.card := Finset.card_pos.mpr ⟨y, hyE⟩
  have hBLo : 2 ≤ B.card := by
    have hSwap : B = (T.filter (fun p => p ∣ X)).filter (fun p => 10 ^ 45 < p) := by
      ext p
      simp only [B, G, Finset.mem_filter]
      tauto
    rw [hSwap]
    exact (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hTCard.le).2
  obtain ⟨r, hr, _, _, _, _, _, _, _, hrBig, hrB, hrE, _, _, _, _, _, _⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hTCard.le
  have hNPos : N.Nonempty := ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨hr, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hrBig⟩, hrB, hrE⟩⟩
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hSeedsN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hCards := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint hSeedsN, Finset.card_union_of_disjoint hBE] at hCards
  change G.card = B.card + E.card + N.card at hCards
  have hNCard : N.card ≤ 4 := by omega
  have hSeedsCard : (B ∪ E).card ≤ 6 := by
    have hNCardPos : 0 < N.card := Finset.card_pos.mpr hNPos
    have hSeedBudget : B.card + E.card ≤ 6 := by omega
    exact (Finset.card_union_of_disjoint hBE).trans_le hSeedBudget
  have hSeedWeight (p : ℕ) (hp : p ∈ B ∪ E) : w p = 1 := by
    rcases Finset.mem_union.mp hp with hpB | hpE
    · obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hpB
      have hpP := (Finset.mem_sdiff.mp (hGT hpG)).1
      exact binary_weight_of_even_seed (hPrimeG p hpG) (hP p hpP).2 (by omega)
        ((binary_normalized_dvd_iff hm4 (hPrimeG p hpG) (by have := hBig p hpG; omega)).mp hpX)
    · obtain ⟨hpG, hpY⟩ := Finset.mem_filter.mp hpE
      have hpP := (Finset.mem_sdiff.mp (hGT hpG)).1
      have hpRaw := (eleven_normalized_dvd_iff he4 (hPrimeG p hpG) (hBig p hpG)).mp hpY
      exact binary_weight_of_even_seed (a := 11) (j := e) (hPrimeG p hpG) (hP p hpP).2 (by omega)
        (by simpa only [Nat.add_comm] using hpRaw)
  have hSeedSum : (∑ p ∈ B ∪ E, w p) ≤ 6 := calc
    _ = ∑ _p ∈ B ∪ E, 1 := Finset.sum_congr rfl hSeedWeight
    _ = (B ∪ E).card := by simp
    _ ≤ _ := hSeedsCard
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  rw [← hSplit, Finset.sum_union hSG, hPart, Finset.sum_union hSeedsN] at hVal
  change (∑ p ∈ S, w p) ≤ 918 at hSmallWeight
  have hBudget : m ≤ 1303 + ∑ p ∈ N, w p := by omega
  obtain ⟨R, hRG, hRCard, hRBig, hRNotB⟩ := two_nonbinary_anchors_of_budget hm hm4
    (Finset.filter_subset _ _) hNCard hNPos hBudget hPrimeG
    (fun p hp => (Finset.mem_filter.mp hp).2.1)
    (fun p hp => core45_large_nonseed_has_successor_supplier h hS hb hCore hp)

  let D := insert (2 ^ m) (insert (11 ^ e) G)
  let Q := ∏ p ∈ C ∪ S, W p
  have hTwoG : (2 : ℕ) ^ m ∉ G := by
    intro hp
    have hExp := ((Nat.Prime.pow_eq_iff (a := 2) (k := m) (hPrimeG _ hp)).mp rfl).2
    omega
  have hGD : G ⊆ D := fun p hp => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  have hDTwo : (2 : ℕ) ^ m ∈ D := Finset.mem_insert_self _ _
  have hDData := core45_far_eighteen_denominator_model h hS hm4 he4 hb hCore hAbsent hTCard.le
  change D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ Q ∧ Q.den ≤ 10 ^ 478 ∧
    Q * (∏ p ∈ D, W p) = 2 at hDData
  obtain ⟨hDCard, hDPos, hQ, hQDen, hQBalance⟩ := hDData
  obtain ⟨U, hUD, hUCard, hUCut, hUProd⟩ := exists_mixed_denominator_prefix
    (k := 4) (by omega : D.card ≤ 9) (by omega : 4 ≤ D.card) hDPos hQ hQDen hQBalance
  change (∀ p ∈ U, p < 10 ^ 3856) at hUCut
  change (∏ p ∈ U, p) ≤ 10 ^ 7230 at hUProd
  have hEarlier : (10 : ℕ) ^ 3856 ≤ 10 ^ 7712 := by decide +kernel
  have hTwoBig : 10 ^ 7712 < (2 : ℕ) ^ m :=
    (by decide +kernel : (10 : ℕ) ^ 7712 < 2 ^ 25619).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hTwoTail : 2 ^ m ∈ D \ U := Finset.mem_sdiff.mpr
    ⟨hDTwo, fun hp => hTwoBig.not_ge ((hUCut _ hp).le.trans hEarlier)⟩
  have hDTailCard : (D \ U).card = 5 := by
    rw [Finset.card_sdiff_of_subset hUD, hDCard, hUCard]
  let V := S ∪ (U ∩ G)
  have hVT : V ⊆ T := Finset.union_subset hST (Finset.inter_subset_right.trans hGT)
  have hVDisjoint : Disjoint S (U ∩ G) := hSG.mono_right Finset.inter_subset_right
  have hVProd : (∏ p ∈ V, p) ≤ 10 ^ (284 + 7230) := by
    rw [Finset.prod_union hVDisjoint, pow_add]
    exact Nat.mul_le_mul hSProd
      ((Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_left
        (fun p hp _ => hDPos p (hUD hp))).trans hUProd)
  have hRestEq : T \ V = G \ U := by
    ext p
    rw [← hSplit]
    simp only [V, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    have hDisjoint : p ∈ S → p ∈ G → False := fun hs hg => Finset.disjoint_left.mp hSG hs hg
    tauto
  have hRestSub : G \ U ⊆ (D \ U).erase (2 ^ m) := by
    intro p hp
    obtain ⟨hpG, hpU⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_erase.mpr ⟨fun hEq => hTwoG (hEq ▸ hpG),
      Finset.mem_sdiff.mpr ⟨hGD hpG, hpU⟩⟩
  have hRestCard : (G \ U).card ≤ 4 := by
    have hCard := Finset.card_le_card hRestSub
    rw [Finset.card_erase_of_mem hTwoTail, hDTailCard] at hCard
    omega
  have hRRest : R ⊆ G \ U := fun p hp => Finset.mem_sdiff.mpr
    ⟨hRG hp, fun hpU => (hRBig p hp).not_ge ((hUCut p hpU).le.trans hEarlier)⟩
  have hSlot : ((T \ V) \ R).card ≤ 2 := by
    rw [hRestEq, Finset.card_sdiff_of_subset hRRest, hRCard]
    omega
  obtain ⟨A, J, hBlocks, hALo, hJLo, _, _⟩ := binary_quotient_two_factor_bounds hm4 (by omega)
  change X = A * J at hBlocks
  have hAB : A * J ∣ ∏ p ∈ T, p := hBlocks ▸ (dvd_mul_right X Y).trans hXY
  have hNoR (p : ℕ) (hp : p ∈ R) : ¬ p ∣ A * J := by
    rw [← hBlocks]
    exact fun hd => hRNotB p hp ((binary_normalized_dvd_iff hm4 (hPrimeG p (hRG hp))
      (by have := hBig p (hRG hp); omega)).mp hd)
  have hBlock {K : ℕ} (hK : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * K) :
      (10 : ℕ) ^ (284 + 7230) * (10 ^ 7712) ^ 1 < K := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5)
    exact ((by decide +kernel : 5 * ((10 : ℕ) ^ (284 + 7230) * (10 ^ 7712) ^ 1) <
      2 ^ 52108).trans_le (Nat.pow_le_pow_right (by decide) (by omega))).trans_le hK
  obtain ⟨H, hH, hHCard, hHBig⟩ := two_anchor_primes (K := 1) hPrimeT hVT hAB hNoR
    hSlot hVProd (by decide +kernel : (0 : ℕ) < 10 ^ 7712) (hBlock hALo) (hBlock hJLo)
  rw [hRestEq] at hH
  have hRH : Disjoint R H := Finset.disjoint_left.mpr fun p hpR hpH =>
    (Finset.mem_sdiff.mp (hH hpH)).2 hpR
  have hRHTail : R ∪ H ⊆ G \ U := Finset.union_subset hRRest (hH.trans Finset.sdiff_subset)
  have hRemain : insert (2 ^ m) (R ∪ H) = D \ U := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hTwoTail (hRHTail.trans (fun p hp =>
        Finset.mem_of_mem_erase (hRestSub hp)))
    · rw [hDTailCard, Finset.card_insert_of_notMem
        (show 2 ^ m ∉ R ∪ H from fun hp => hTwoG (Finset.mem_sdiff.mp (hRHTail hp)).1),
        Finset.card_union_of_disjoint hRH, hRCard, hHCard]
  have hFloor (p : ℕ) (hp : p ∈ D \ U) : 10 ^ 7712 ≤ p := by
    rw [← hRemain] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hTwoBig.le
    · exact (Finset.mem_union.mp hp).elim (fun h => (hRBig p h).le) (fun h => (hHBig p h).le)
  let Q' := Q * ∏ p ∈ U, W p
  have hQ' : 0 ≤ Q' := mul_nonneg hQ (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p))
  have hQ'Den : Q'.den ≤ 10 ^ (478 + 7230) := by
    rw [pow_add]
    exact (mixed_denominator_prefix_den_le (R := Q) (fun p hp => hDPos p (hUD hp))).trans
      (Nat.mul_le_mul hQDen hUProd)
  have hQ'Balance : Q' * ∏ p ∈ D \ U, W p = 2 := by
    dsimp only [Q']
    rw [mul_assoc, mul_comm (∏ p ∈ U, W p), Finset.prod_sdiff hUD]
    exact hQBalance
  obtain ⟨p, hp, hpSmall⟩ := mixed_denominator_correction_has_small
    (L := 10 ^ 7712) (Finset.card_pos.mp (by omega : 0 < (D \ U).card))
    (by omega : (D \ U).card ≤ 9) (fun p hp => hDPos p (Finset.mem_sdiff.mp hp).1) hQ'
    ((Nat.mul_le_mul_left 1022 hQ'Den).trans_lt (by decide +kernel)) hQ'Balance
  exact hpSmall.not_ge (hFloor p hp)

#print axioms core45_far_m_lt_104218_at_seven_large

end OMA.Erdos1052Z11FarSevenLargeBinaryBound
