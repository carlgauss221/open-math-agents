import Erdos1052Z11MixedDenominatorGap
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11SixLargeElevenSupplier
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11TwoAnchorPrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeNonseedBinaryBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11MixedDenominatorGap
  (exists_mixed_denominator_prefix mixed_denominator_prefix_den_le
    mixed_denominator_correction_has_small)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eighteen_denominator_model)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11TwoAnchorPrimes (two_anchor_primes)
open private W weight_one from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private large_eleven_supplier_of_weight_budget_for from Erdos1052Z11SixLargeElevenSupplier

set_option exponentiation.threshold 50000
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- A high binary exponent and two very large nonbinary primes leave too few
weights to meet the fourth rational gap when the eleven power is also large. -/
theorem core45_far_four_step_gap_of_two_nonbinary_primes {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (hm : 48494 ≤ padicValNat 2 n)
    (hElevenBig : (10 : ℕ) ^ 3856 < 11 ^ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → (∏ p ∈ K, p) ≤ 10 ^ 68 → ∀ R ⊆ G, R.card = 2 →
      (∀ p ∈ R, 10 ^ 3856 < p) → (∀ p ∈ R, ¬ p ∣ (2 ^ m + 1) / 5) → False := by
  intro P C T S G m e K hCount hKProd R hRG hRCard hRBig hNotX
  let X := (2 ^ m + 1) / 5
  let L := (10 : ℕ) ^ 3856
  change 48494 ≤ m at hm
  change L < (11 : ℕ) ^ e at hElevenBig
  have hTwoBig : L < (2 : ℕ) ^ m :=
    (by decide +kernel : (10 : ℕ) ^ 3856 < 2 ^ 15729).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hGCard : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hKS : K ⊆ S := Finset.filter_subset _ _
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 :=
    hP p (Finset.mem_sdiff.mp hp).1
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hpS hpG =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  let Q := ∏ p ∈ C ∪ S, W p
  have hDData := core45_far_eighteen_denominator_model h hS hm4 he4 hb hCore hAbsent hCount
  change D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ Q ∧ Q.den ≤ 10 ^ 478 ∧
    Q * (∏ p ∈ D, W p) = 2 at hDData
  obtain ⟨hDCard, hDPos, hQ, hQDen, hQBalance⟩ := hDData
  obtain ⟨U, hUD, hUCard, hUCut, hUProd⟩ := exists_mixed_denominator_prefix
    (k := 3) hDCard.le (by omega) hDPos hQ hQDen hQBalance
  change (∀ p ∈ U, p < 10 ^ 1928) at hUCut
  change (∏ p ∈ U, p) ≤ 10 ^ 3374 at hUProd
  have hUSmall (p : ℕ) (hp : p ∈ U) : p < L :=
    (hUCut p hp).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have hUG : U ⊆ G := by
    intro p hp
    have hpD := hUD hp
    change p ∈ insert (2 ^ m) (insert (11 ^ e) G) at hpD
    rcases Finset.mem_insert.mp hpD with rfl | hpD
    · exact (hUSmall _ hp).not_ge hTwoBig.le |>.elim
    rcases Finset.mem_insert.mp hpD with rfl | hpG
    · exact (hUSmall _ hp).not_ge hElevenBig.le |>.elim
    · exact hpG
  have hRRest : R ⊆ G \ U := fun p hp => Finset.mem_sdiff.mpr
    ⟨hRG hp, fun hpU => (hUSmall p hpU).not_ge (hRBig p hp).le⟩
  have hRestCard : (G \ U).card = 4 := by
    rw [Finset.card_sdiff_of_subset hUG, hGCard, hUCard]

  let T₀ := T.filter (fun p => p ∣ X)
  let V := (K ∩ T₀) ∪ (U ∩ T₀)
  have hPrimeT₀ (p : ℕ) (hp : p ∈ T₀) : p.Prime :=
    (hPrimeT p (Finset.mem_filter.mp hp).1).1
  have hVT₀ : V ⊆ T₀ := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hVDisjoint : Disjoint (K ∩ T₀) (U ∩ T₀) :=
    hSG.mono (Finset.inter_subset_left.trans hKS) (Finset.inter_subset_left.trans hUG)
  have hVProd : (∏ p ∈ V, p) ≤ 10 ^ (68 + 3374) := by
    rw [Finset.prod_union hVDisjoint, pow_add]
    exact Nat.mul_le_mul
      ((Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_left
        (fun p hp _ => (hPrimeT p (hST (hKS hp))).1.pos)).trans hKProd)
      ((Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_left
        (fun p hp _ => hDPos p (hUD hp))).trans hUProd)
  have hRestSub : (T₀ \ V) \ R ⊆ (G \ U) \ R := by
    intro p hp
    obtain ⟨hpRest, hpNotR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpT₀, hpNotV⟩ := Finset.mem_sdiff.mp hpRest
    obtain ⟨hpT, hpX⟩ := Finset.mem_filter.mp hpT₀
    have hpLarge : 10 ^ 45 < p := by
      by_contra! hpSmall
      have hpRaw : p ∣ 2 ^ m + 1 := hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
      have hpK : p ∈ K := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩, Or.inl hpRaw⟩
      exact hpNotV (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpK, hpT₀⟩))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hpT, hpLarge⟩, fun hpU =>
        hpNotV (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hpU, hpT₀⟩))⟩, hpNotR⟩
  have hSlot : ((T₀ \ V) \ R).card ≤ 2 := by
    refine (Finset.card_le_card hRestSub).trans ?_
    rw [Finset.card_sdiff_of_subset hRRest, hRestCard, hRCard]
  have hXProd : (∏ p ∈ T₀, p) = X :=
    (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).1
  obtain ⟨A, J, hBlocks, hALo, hJLo, _, _⟩ := binary_quotient_two_factor_bounds hm4 (by omega)
  change X = A * J at hBlocks
  have hAB : A * J ∣ ∏ p ∈ T₀, p := by rw [hXProd, hBlocks]
  have hNoR (p : ℕ) (hp : p ∈ R) : ¬ p ∣ A * J := hBlocks ▸ hNotX p hp
  have hBlock {Z : ℕ} (hZ : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * Z) :
      (10 : ℕ) ^ (68 + 3374) * L ^ 1 < Z := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5)
    exact ((by decide +kernel : 5 * ((10 : ℕ) ^ (68 + 3374) * (10 ^ 3856) ^ 1) <
      2 ^ 24246).trans_le (Nat.pow_le_pow_right (by decide) (by omega))).trans_le hZ
  obtain ⟨H, hH, hHCard, hHBig⟩ := two_anchor_primes (K := 1) hPrimeT₀ hVT₀ hAB hNoR
    hSlot hVProd (by decide +kernel : (0 : ℕ) < 10 ^ 3856) (hBlock hALo) (hBlock hJLo)
  have hHRest := hH.trans hRestSub
  have hRH : Disjoint R H := Finset.disjoint_left.mpr fun p hpR hpH =>
    (Finset.mem_sdiff.mp (hHRest hpH)).2 hpR
  have hCover : R ∪ H = G \ U := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset hRRest (hHRest.trans Finset.sdiff_subset)
    · rw [hRestCard, Finset.card_union_of_disjoint hRH, hRCard, hHCard]
  have hFloor (p : ℕ) (hp : p ∈ D \ U) : L ≤ p := by
    obtain ⟨hpD, hpNotU⟩ := Finset.mem_sdiff.mp hp
    change p ∈ insert (2 ^ m) (insert (11 ^ e) G) at hpD
    rcases Finset.mem_insert.mp hpD with rfl | hpD
    · exact hTwoBig.le
    rcases Finset.mem_insert.mp hpD with rfl | hpG
    · exact hElevenBig.le
    · have hpTail : p ∈ G \ U := Finset.mem_sdiff.mpr ⟨hpG, hpNotU⟩
      rw [← hCover] at hpTail
      exact (Finset.mem_union.mp hpTail).elim (fun hpR => (hRBig p hpR).le)
        (fun hpH => (hHBig p hpH).le)
  have hDTailCard : (D \ U).card = 6 := by
    rw [Finset.card_sdiff_of_subset hUD, hDCard, hUCard]
  let Q' := Q * ∏ p ∈ U, W p
  have hQ' : 0 ≤ Q' := mul_nonneg hQ (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p))
  have hQ'Den : Q'.den ≤ 10 ^ (478 + 3374) := by
    rw [pow_add]
    exact (mixed_denominator_prefix_den_le (R := Q) (fun p hp => hDPos p (hUD hp))).trans
      (Nat.mul_le_mul hQDen hUProd)
  have hQ'Balance : Q' * ∏ p ∈ D \ U, W p = 2 := by
    dsimp only [Q']
    rw [mul_assoc, mul_comm (∏ p ∈ U, W p), Finset.prod_sdiff hUD]
    exact hQBalance
  obtain ⟨p, hp, hpSmall⟩ := mixed_denominator_correction_has_small
    (L := L) (Finset.card_pos.mp (by omega : 0 < (D \ U).card))
    (by omega : (D \ U).card ≤ 9) (fun p hp => hDPos p (Finset.mem_sdiff.mp hp).1) hQ'
    ((Nat.mul_le_mul_left 1022 hQ'Den).trans_lt
      (by decide +kernel : (1022 : ℕ) * 10 ^ (478 + 3374) < 10 ^ 3856)) hQ'Balance
  exact hpSmall.not_ge (hFloor p hp)

/-- Three absorbed denominators and four large exterior primes bound the binary
exponent when at most three large exterior primes divide neither seed. -/
theorem core45_far_m_lt_48494_of_at_most_three_large_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → N.card ≤ 3 → (∏ p ∈ K, p) ≤ 10 ^ 68 → m < 48494 := by
  classical
  intro P C T S G m e N K hCount hNCard hKProd
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  by_contra! hm
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let L := (10 : ℕ) ^ 3856
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  obtain ⟨_, hGCard, _, _, hSmallWeight⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change G.card = 7 at hGCard
  change (∑ p ∈ S, w p) ≤ 918 at hSmallWeight
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hNSub : N ⊆ G := Finset.filter_subset _ _
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 :=
    hP p (Finset.mem_sdiff.mp hp).1
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hpS hpG =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hSplit : S ∪ G = T := by
    ext p
    simp only [S, G, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp => hp.elim And.left And.left, fun hp =>
      (le_or_gt p (10 ^ 45)).elim (fun hLe => Or.inl ⟨hp, hLe⟩)
        (fun hGt => Or.inr ⟨hp, hGt⟩)⟩
  obtain ⟨r₀, hr₀, _, _, _, _, _, _, _, hr₀Big, hr₀B, hr₀E, _, _, _, _, _, _⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hNPos : N.Nonempty := ⟨r₀, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨hr₀, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hr₀Big⟩,
      hr₀B, hr₀E⟩⟩
  have hSeedCard : (G \ N).card ≤ 6 := by
    rw [Finset.card_sdiff_of_subset hNSub, hGCard]
    have hNCardPos := Finset.card_pos.mpr hNPos
    omega
  have hSeedWeight (p : ℕ) (hp : p ∈ G \ N) : w p = 1 := by
    obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpOdd⟩ := hPrimeT p (hGT hpG)
    by_cases hpB : p ∣ 2 ^ m + 1
    · exact binary_weight_of_even_seed hpPrime hpOdd (by omega) hpB
    · have hpE : p ∣ 1 + 11 ^ e := by
        by_contra hNoE
        exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hpB, hNoE⟩)
      exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpOdd (by omega)
        (by simpa only [Nat.add_comm] using hpE)
  have hSeedSum : (∑ p ∈ G \ N, w p) ≤ 6 := calc
    _ = ∑ _p ∈ G \ N, 1 := Finset.sum_congr rfl hSeedWeight
    _ = (G \ N).card := by simp
    _ ≤ _ := hSeedCard
  have hVal : m = (∑ p ∈ T, w p) + 379 :=
    exterior_binary_weight hP hBalance hm4 he4 hb hCP
  have hGSum : (∑ p ∈ G \ N, w p) + (∑ p ∈ N, w p) = ∑ p ∈ G, w p :=
    Finset.sum_sdiff hNSub
  rw [← hSplit, Finset.sum_union hSG, ← hGSum] at hVal
  have hBudget : m ≤ 3 * 435 + ∑ p ∈ N, w p := by omega
  have hGate : 12 * (435 + 6) ≤ m := by omega
  obtain ⟨hPrimeG, hNext, hNoBinary, hBinaryBound⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 435) h hS hm4 he4 hb hCore hGate
  obtain ⟨r, hrN, y, hyG, hyRaw, hry, hrWeight⟩ :=
    large_eleven_supplier_of_weight_budget_for (e := e) (loss := 435) (G := G) hGate
      hNPos hNCard hBudget hPrimeG hNext hNoBinary hBinaryBound
  have hrG : r ∈ G := hNSub hrN
  have hPower : 2 ^ (m / 3 - 435) ≤ r + 1 := Nat.le_of_dvd (by omega)
    ((pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd)
  have hLargePow : (10 : ℕ) ^ 3856 + 2 < 2 ^ 15729 := by decide +kernel
  have hrBig : L + 1 < r := by
    have hLower := hLargePow.trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 15729 ≤ m / 3 - 435)).trans hPower)
    change L + 2 < r + 1 at hLower
    exact Nat.lt_of_succ_lt_succ hLower
  have hyBig : L < y := ((Nat.le_succ L).trans_lt hrBig).trans hry
  have hElevenBig : L < (11 : ℕ) ^ e := by
    have hyLe : y ≤ 1 + (11 : ℕ) ^ e := Nat.le_of_dvd (by positivity) hyRaw
    apply Nat.lt_of_succ_lt_succ
    calc
      L + 1 < y := hrBig.trans hry
      _ ≤ 1 + (11 : ℕ) ^ e := hyLe
      _ = (11 : ℕ) ^ e + 1 := Nat.add_comm _ _
  let R : Finset ℕ := {r, y}
  have hRCard : R.card = 2 := Finset.card_pair hry.ne
  have hRG : R ⊆ G := Finset.insert_subset hrG (Finset.singleton_subset_iff.mpr hyG)
  have hRBig (p : ℕ) (hp : p ∈ R) : L < p := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (Nat.le_succ L).trans_lt hrBig
    · exact hyBig
  obtain ⟨_, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X.Coprime Y at hCoprime
  have hNotX (p : ℕ) (hp : p ∈ R) : ¬ p ∣ X := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp
    · rw [hp]
      have hrNotRaw : ¬ r ∣ 2 ^ m + 1 := (Finset.mem_filter.mp hrN).2.1
      have hrFive : 5 < r :=
        (by decide : (5 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hrG).2
      exact fun hd => hrNotRaw ((binary_normalized_dvd_iff hm4 (hPrimeG r hrG).1 hrFive).mp hd)
    · rw [hp]
      have hy122 : 122 < y :=
        (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
      have hyY : y ∣ Y :=
        (eleven_normalized_dvd_iff he4 (hPrimeG y hyG).1 hy122).mpr hyRaw
      exact ((hPrimeG y hyG).1.coprime_iff_not_dvd).mp
        (hCoprime.coprime_dvd_right hyY).symm

  exact core45_far_four_step_gap_of_two_nonbinary_primes h hS hm4 he4 hb hCore hAbsent
    hm hElevenBig hCount hKProd R hRG hRCard hRBig hNotX

#print axioms core45_far_four_step_gap_of_two_nonbinary_primes
#print axioms core45_far_m_lt_48494_of_at_most_three_large_nonseeds

end OMA.Erdos1052Z11FarThreeNonseedBinaryBound
