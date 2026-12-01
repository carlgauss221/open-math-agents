import Erdos1052Z11FarUpperMiddleElevenClose
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11FarSingleLargeElevenWeight
import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11TwoLargeBinarySophieCofactors
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11FiveLargeSupportDistribution
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreePrefixSupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarUpperMiddleElevenClose (core45_far_e_ge_3722_of_26530_le)
open OMA.Erdos1052Z11FarEighteenDenominatorModel
  (core45_far_eleven_small_product core45_far_eighteen_denominator_model)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix)
open private W from Erdos1052Z11Without240283
open private core45_sophie_large_blocks from Erdos1052Z11TwoLargeBinarySophieCofactors
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 14000

private theorem two_above_floor_of_three_product {B : Finset ℕ} {L H : ℕ}
    (hCard : B.card = 3) (hUpper : ∀ p ∈ B, p ≤ H) (hProd : H * L ^ 2 < ∏ p ∈ B, p) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ L < a ∧ L < b := by
  by_contra hNoPair
  have hNonempty : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, hTop⟩ := B.exists_max_image id hNonempty
  have hLow (p : ℕ) (hp : p ∈ B.erase a) : p ≤ L := by
    by_contra! hHigh
    obtain ⟨hpNe, hpB⟩ := Finset.mem_erase.mp hp
    exact hNoPair ⟨a, ha, p, hpB, hpNe.symm, hHigh.trans_le (hTop p hpB), hHigh⟩
  have hRest : (B.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hCard]
  have hRestProd : (∏ p ∈ B.erase a, p) ≤ L ^ 2 := calc
    _ ≤ ∏ _p ∈ B.erase a, L := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hLow
    _ = _ := by rw [Finset.prod_const, hRest]
  exact hProd.not_ge (calc
    _ = a * ∏ p ∈ B.erase a, p := (Finset.mul_prod_erase B (fun p => p) ha).symm
    _ ≤ H * L ^ 2 := Nat.mul_le_mul (hUpper a ha) hRestProd)

private theorem binary_weight_of_two_small_product {R : Finset ℕ}
    (hCard : R.card = 2) (hPos : ∀ p ∈ R, 0 < p) (hProduct : (∏ p ∈ R, p) ≤ 10 ^ 3329) :
    (∑ p ∈ R, padicValNat 2 (p + 1)) ≤ 11060 := by
  have hUpper : (∏ p ∈ R, (p + 1)) < 2 ^ 11061 := calc
    _ ≤ ∏ p ∈ R, 2 * p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
      have := hPos p hp
      omega
    _ = 2 ^ 2 * (∏ p ∈ R, p) := by rw [Finset.prod_mul_distrib, Finset.prod_const, hCard]
    _ ≤ 4 * 10 ^ 3329 := Nat.mul_le_mul_left _ hProduct
    _ < _ := by decide +kernel
  by_contra! hTooLarge
  have hVal : 11061 ≤ (∏ p ∈ R, (p + 1)).factorization 2 := by
    rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)]
    simpa only [Nat.factorization_def _ Nat.prime_two] using Nat.succ_le_of_lt hTooLarge
  have hProdPos : 0 < ∏ p ∈ R, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  exact hUpper.not_ge (Nat.le_of_dvd hProdPos
    ((Nat.prime_two.pow_dvd_iff_le_factorization hProdPos.ne').mpr hVal))

/-- Two large binary seed divisors and the large eleven seed divisor stay
outside the three-term denominator prefix. Only one of the three large primes
outside the seeds can stay outside that prefix with them. -/
theorem core45_far_three_prefix_eleven_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → B.card = 3 → E.card = 1 → N.card = 3 →
      ∃ r ∈ N, ∃ y ∈ E, r + 1 ≤ y ∧ r ∣ y + 1 ∧ m - 12364 ≤ padicValNat 2 (r + 1) ∧
        ∀ s ∈ N.erase r, s < 10 ^ 1928 := by
  intro P T G m e B E N hCount hm hBCard hECard hNCard
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let Q := T.filter (fun p => p ∣ X)
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let L := (10 : ℕ) ^ 1928
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 :=
    hP p (Finset.mem_sdiff.mp hp).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ≠ 2 := hPrimeT p (hGT hp)
  have hGSize (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨_, hGCard, _, _, hSmallWeight⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change G.card = 7 at hGCard
  change (∑ p ∈ S, w p) ≤ 918 at hSmallWeight
  have hSeedCard : (G \ N).card ≤ 7 :=
    (Finset.card_le_card Finset.sdiff_subset).trans hGCard.le
  have hSeedWeight (p : ℕ) (hp : p ∈ G \ N) : w p = 1 := by
    obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hPrimeG p hpG
    have hSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      by_contra! hNeither
      exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hNeither.1, hNeither.2⟩)
    rcases hSeed with hpB | hpE
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega) hpB
    · exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hpE)
  have hSeedSum : (∑ p ∈ G \ N, w p) ≤ 7 := calc
    _ = ∑ _p ∈ G \ N, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = (G \ N).card := by simp
    _ ≤ _ := hSeedCard
  have hTail : T \ S = G := by
    ext p
    simp only [S, G, Finset.mem_sdiff, Finset.mem_filter]
    rw [← not_le]
    tauto
  have hTailSum : (∑ p ∈ G, w p) + ∑ p ∈ S, w p = ∑ p ∈ T, w p := by
    rw [← hTail]
    exact Finset.sum_sdiff (Finset.filter_subset _ _)
  have hGSum : (∑ p ∈ G \ N, w p) + ∑ p ∈ N, w p = ∑ p ∈ G, w p :=
    Finset.sum_sdiff hNG
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  have hBudget : m ≤ 1304 + ∑ p ∈ N, w p := by omega

  have hNPos : N.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hrN, hMax⟩ := N.exists_max_image w hNPos
  have hSumMax : (∑ p ∈ N, w p) ≤ 3 * w r := calc
    _ ≤ ∑ _p ∈ N, w r := Finset.sum_le_sum hMax
    _ = 3 * w r := by simp [hNCard]
  have hrHeavy : m / 3 - 435 ≤ w r := by omega
  have hrPower : (2 : ℕ) ^ (m / 3 - 435) ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r) ((pow_dvd_pow 2 hrHeavy).trans pow_padicValNat_dvd)
  have hrBig : L < r := by
    apply Nat.lt_of_succ_lt_succ
    exact ((by decide +kernel : (10 : ℕ) ^ 1928 + 1 < 2 ^ 8408).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))).trans_le hrPower
  have hGate : 12 * (435 + 6) ≤ m := by omega
  obtain ⟨_, hNext, hNoBinary, hBinaryCeiling⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 435) h hS hm4 he4 hb hCore hGate

  have hKProd : (∏ p ∈ K, p) ≤ 10 ^ 68 :=
    (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hSQK : S ∩ Q ⊆ K := by
    intro p hp
    obtain ⟨hpS, hpQ⟩ := Finset.mem_inter.mp hp
    have hpX := (Finset.mem_filter.mp hpQ).2
    exact Finset.mem_filter.mpr
      ⟨hpS, Or.inl (hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))⟩
  have hSmallBinaryProd : (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 68 := by
    refine (Finset.prod_le_prod_of_subset_of_one_le' hSQK ?_).trans hKProd
    intro p hp _
    exact (hPrimeT p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.pos
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  obtain ⟨_, _, _, _, _, _, _, _, _, hRawBinary⟩ := core45_sophie_large_blocks
    h hS hm4 he4 hb hCore (Nat.pow_le_pow_right (by decide) (by decide)) hSProd
  change 2 ^ m + 1 = 5 * (∏ p ∈ S ∩ Q, p) * ∏ p ∈ B, p at hRawBinary
  let H := (2 : ℕ) ^ (m / 2 + 1)
  have hBinaryLarge : H * L ^ 2 < ∏ p ∈ B, p := by
    have hGap : 5 * 10 ^ 68 * L ^ 2 < (2 : ℕ) ^ (2 * (m / 4)) :=
      (by decide +kernel : 5 * 10 ^ 68 * ((10 : ℕ) ^ 1928) ^ 2 < 2 ^ 13264).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    apply Nat.lt_of_mul_lt_mul_left (a := 5 * 10 ^ 68)
    calc
      _ = (5 * 10 ^ 68 * L ^ 2) * H := by ac_rfl
      _ < 2 ^ (2 * (m / 4)) * H := Nat.mul_lt_mul_of_pos_right hGap (Nat.pow_pos Nat.zero_lt_two)
      _ = 2 ^ m := by
        dsimp only [H]
        rw [← pow_add, show 2 * (m / 4) + (m / 2 + 1) = m by omega]
      _ < 2 ^ m + 1 := Nat.lt_succ_self _
      _ = 5 * (∏ p ∈ S ∩ Q, p) * ∏ p ∈ B, p := hRawBinary
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hSmallBinaryProd)
  have hBinaryUpper (p : ℕ) (hp : p ∈ B) : p ≤ H := by
    obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hp
    exact hBinaryCeiling p hpG (hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  obtain ⟨a, haB, c, hcB, hac, haBig, hcBig⟩ :=
    two_above_floor_of_three_product hBCard hBinaryUpper hBinaryLarge

  have heLo : 3722 ≤ e := core45_far_e_ge_3722_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  obtain ⟨y, hESet⟩ := Finset.card_eq_one.mp hECard
  have hyE : y ∈ E := hESet ▸ Finset.mem_singleton_self y
  let A := ∏ p ∈ S.filter (fun p => p ∣ Y), p
  obtain ⟨_, hA, _, hRawEleven, _⟩ :=
    core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent hCount hECard hyE
  change A ≤ 10 ^ 68 at hA
  change 1 + 11 ^ e = 122 * A * y at hRawEleven
  have hyBig : L < y := by
    by_contra! hySmall
    have hGap : 122 * 10 ^ 68 * L < (11 : ℕ) ^ e :=
      (by decide +kernel : 122 * 10 ^ 68 * (10 : ℕ) ^ 1928 < 11 ^ 3722).trans_le
        (Nat.pow_le_pow_right (by decide) heLo)
    have hUpper := Nat.mul_le_mul (Nat.mul_le_mul_left 122 hA) hySmall
    rw [← hRawEleven] at hUpper
    exact hGap.not_ge ((Nat.le_add_left _ 1).trans hUpper)
  have hmPow : L < (2 : ℕ) ^ m :=
    (by decide +kernel : (10 : ℕ) ^ 1928 < 2 ^ 6406).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hePow : L < (11 : ℕ) ^ e :=
    (by decide +kernel : (10 : ℕ) ^ 1928 < 11 ^ 3722).trans_le
      (Nat.pow_le_pow_right (by decide) heLo)
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  let J := ∏ p ∈ C ∪ S, W p
  have hModel := core45_far_eighteen_denominator_model h hS hm4 he4 hb hCore hAbsent hCount
  change D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ J ∧ J.den ≤ 10 ^ 478 ∧
    J * (∏ p ∈ D, W p) = 2 at hModel
  obtain ⟨hDCard, hDPos, hJ, hJDen, hJBalance⟩ := hModel
  obtain ⟨U, hUD, hUCard, hUCut, hUProd⟩ := exists_mixed_denominator_prefix
    (k := 3) hDCard.le (by omega) hDPos hJ hJDen hJBalance
  change ∀ p ∈ U, p < L at hUCut
  change (∏ p ∈ U, p) ≤ 10 ^ 3374 at hUProd
  have hUG : U ⊆ G := by
    intro p hp
    rcases Finset.mem_insert.mp (hUD hp) with hpM | hpD
    · exact False.elim ((hUCut p hp).not_ge (hpM.symm ▸ hmPow.le))
    rcases Finset.mem_insert.mp hpD with hpE | hpG
    · exact False.elim ((hUCut p hp).not_ge (hpE.symm ▸ hePow.le))
    · exact hpG

  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => (hPrimeG p hp).1) hGSize hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hay : a ≠ y := fun hEq => Finset.disjoint_left.mp hBE haB (hEq.symm ▸ hyE)
  have hcy : c ≠ y := fun hEq => Finset.disjoint_left.mp hBE hcB (hEq.symm ▸ hyE)
  have har : a ≠ r := fun hEq => Finset.disjoint_left.mp hBN haB (hEq.symm ▸ hrN)
  have hcr : c ≠ r := fun hEq => Finset.disjoint_left.mp hBN hcB (hEq.symm ▸ hrN)
  have hyr : y ≠ r := fun hEq => Finset.disjoint_left.mp hEN hyE (hEq.symm ▸ hrN)
  let V : Finset ℕ := {a, c, y, r}
  have hVCard : V.card = 4 := by
    have haOut : a ∉ ({c, y, r} : Finset ℕ) := by simp [hac, hay, har]
    have hcOut : c ∉ ({y, r} : Finset ℕ) := by simp [hcy, hcr]
    dsimp only [V]
    rw [Finset.card_insert_of_notMem haOut, Finset.card_insert_of_notMem hcOut, Finset.card_pair hyr]
  have hMarked {p : ℕ} (hpG : p ∈ G) (hpBig : L < p) : p ∈ G \ U :=
    Finset.mem_sdiff.mpr ⟨hpG, fun hpU => (hUCut p hpU).not_ge hpBig.le⟩
  have hVSub : V ⊆ G \ U := Finset.insert_subset (hMarked (hBG haB) haBig)
    (Finset.insert_subset (hMarked (hBG hcB) hcBig)
      (Finset.insert_subset (hMarked (hEG hyE) hyBig)
        (Finset.singleton_subset_iff.mpr (hMarked (hNG hrN) hrBig))))
  have hDiffCard : (G \ U).card = 4 := by rw [Finset.card_sdiff_of_subset hUG, hGCard, hUCard]
  have hCover : G \ U = V :=
    (Finset.eq_of_subset_of_card_le hVSub (by rw [hDiffCard, hVCard])).symm
  have hSmallSub : N.erase r ⊆ U := by
    intro p hp
    obtain ⟨hpNe, hpN⟩ := Finset.mem_erase.mp hp
    by_contra hpOut
    have hpV : p ∈ V := hCover ▸ Finset.mem_sdiff.mpr ⟨hNG hpN, hpOut⟩
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hpV
    rcases hpV with hpA | hpC | hpY | hpR
    · exact Finset.disjoint_left.mp hBN (hpA.symm ▸ haB) hpN
    · exact Finset.disjoint_left.mp hBN (hpC.symm ▸ hcB) hpN
    · exact Finset.disjoint_left.mp hEN (hpY.symm ▸ hyE) hpN
    · exact hpNe hpR
  have hRestCard : (N.erase r).card = 2 := by rw [Finset.card_erase_of_mem hrN, hNCard]
  have hExtra : (U \ N.erase r).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hSmallSub, hUCard, hRestCard]
    decide)
  obtain ⟨p, hp⟩ := hExtra
  obtain ⟨hpU, hpOut⟩ := Finset.mem_sdiff.mp hp
  have hpFloor : (10 : ℕ) ^ 45 ≤ p := (Finset.mem_filter.mp (hUG hpU)).2.le
  have hRestProduct : (∏ q ∈ N.erase r, q) ≤ 10 ^ 3329 := by
    refine Nat.le_of_mul_le_mul_left ?_ (by decide +kernel : 0 < (10 : ℕ) ^ 45)
    calc
      _ ≤ p * ∏ q ∈ N.erase r, q := Nat.mul_le_mul_right _ hpFloor
      _ = ∏ q ∈ insert p (N.erase r), q := by rw [Finset.prod_insert hpOut]
      _ ≤ ∏ q ∈ U, q := Finset.prod_le_prod_of_subset_of_one_le'
        (Finset.insert_subset hpU hSmallSub) (fun q hq _ => hDPos q (hUD hq))
      _ ≤ 10 ^ 3374 := hUProd
      _ = 10 ^ 45 * (10 : ℕ) ^ 3329 := pow_add (10 : ℕ) 45 3329
  have hRestWeight : (∑ q ∈ N.erase r, w q) ≤ 11060 :=
    binary_weight_of_two_small_product hRestCard (fun q hq => hDPos q (hUD (hSmallSub hq))) hRestProduct
  rw [← Finset.sum_erase_add N w hrN] at hBudget
  have hrWeight : m - 12364 ≤ w r := by omega
  obtain ⟨z, hzG, hrz, hrDvd⟩ := hNext r hrN
  have hzRawEleven : z ∣ 1 + 11 ^ e := by
    by_contra hzNoEleven
    have hzN : z ∈ N := Finset.mem_filter.mpr ⟨hzG, hNoBinary r hrN hrHeavy z hzG hrDvd, hzNoEleven⟩
    have hzRest : z ∈ N.erase r := Finset.mem_erase.mpr ⟨by omega, hzN⟩
    exact (hUCut z (hSmallSub hzRest)).not_ge (hrBig.le.trans ((Nat.le_succ r).trans hrz))
  have hzE : z ∈ E := Finset.mem_filter.mpr
    ⟨hzG, (eleven_normalized_dvd_iff he4 (hPrimeG z hzG).1 (hGSize z hzG)).mpr hzRawEleven⟩
  exact ⟨r, hrN, z, hzE, hrz, hrDvd, hrWeight, fun q hq => hUCut q (hSmallSub hq)⟩

#print axioms core45_far_three_prefix_eleven_supplier

end OMA.Erdos1052Z11FarThreePrefixSupplier
