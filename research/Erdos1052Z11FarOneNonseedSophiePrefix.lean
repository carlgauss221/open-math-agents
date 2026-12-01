import Erdos1052Z11FarOneNonseedSupplier
import Erdos1052Z11FarUpperMiddleElevenClose
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11ElevenSquareSeedBlocks
import Erdos1052Z11SeedSuccessorShapeBound
import Erdos1052Z11AtLeastTwoLargeNonseeds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarOneNonseedSophiePrefix

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarOneNonseedSupplier (core45_far_one_nonseed_eleven_supplier)
open OMA.Erdos1052Z11FarUpperMiddleElevenClose (core45_far_e_ge_3722_of_26530_le)
open OMA.Erdos1052Z11FarEighteenDenominatorModel
  (core45_far_eleven_small_product core45_far_eighteen_denominator_model)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11SeedSuccessorShapeBound (core45_seed_successor_shape_bound)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private W from Erdos1052Z11Without240283
open private raw_sophie_blocks_ge from Erdos1052Z11AtLeastTwoLargeNonseeds

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 20000

/-- With one large nonseed, each binary block has one prime outside the
three-element prefix. One block has a small cofactor and its prime's
successor forces a large eleven power in the shifted block. -/
theorem core45_far_one_nonseed_sophie_shift {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → N.card = 1 →
      ∃ F d : ℕ, (F = sophieMinus (m / 2) ∨ F = sophiePlus (m / 2)) ∧
        0 < d ∧ d ≤ 5 * 10 ^ 1755 ∧ 11 ^ 1689 ∣ F + d := by
  intro P T G m e N hCount hm hN
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let s := m / 2
  let L := (10 : ℕ) ^ 1928
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hsLo : 13265 ≤ s := by dsimp only [s]; omega
  have heLo : 3722 ≤ e := core45_far_e_ge_3722_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP {p : ℕ} (hp : p ∈ T) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (hTP hp)).1
  have hFive : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have hRaw {p : ℕ} (hp : p ∣ X) : p ∣ 2 ^ m + 1 := hp.trans (Nat.div_dvd_of_dvd hFive)
  obtain ⟨hXY, hCoprimeXY⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change X.Coprime Y at hCoprimeXY
  have hXDvd : X ∣ ∏ p ∈ T, p := (dvd_mul_right X Y).trans hXY
  obtain ⟨r, hrN, y, hyE, hrBefore, _, hrWeight, _⟩ :=
    core45_far_one_nonseed_eleven_supplier h hS hm4 he4 hb hCore hAbsent hCount hm hN
  change r ∈ N at hrN
  change y ∈ G.filter (fun p => p ∣ Y) at hyE
  change m - 1304 ≤ padicValNat 2 (r + 1) at hrWeight
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyE
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hrNeY : r ≠ y := by omega
  have hrNotX : ¬ r ∣ X := fun hd => (Finset.mem_filter.mp hrN).2.1 (hRaw hd)
  have hyNotX : ¬ y ∣ X :=
    (hPrimeT y (hGT hyG)).coprime_iff_not_dvd.mp (hCoprimeXY.coprime_dvd_right hyY).symm
  have hNSet : N = {r} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr hrN) (by rw [hN, Finset.card_singleton])).symm
  have hGCard : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  let R := ∏ p ∈ C ∪ S, W p
  have hModel := core45_far_eighteen_denominator_model h hS hm4 he4 hb hCore hAbsent hCount
  change D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ R ∧ R.den ≤ 10 ^ 478 ∧
    R * (∏ p ∈ D, W p) = 2 at hModel
  obtain ⟨hDCard, hDPos, hR, hRDen, hRBalance⟩ := hModel
  obtain ⟨U, hUD, hUCard, hUCut, hUProd⟩ := exists_mixed_denominator_prefix
    (k := 3) hDCard.le (by omega) hDPos hR hRDen hRBalance
  change ∀ p ∈ U, p < L at hUCut
  change (∏ p ∈ U, p) ≤ 10 ^ 3374 at hUProd
  have hLBits : L + 1 < (2 : ℕ) ^ 6405 := by decide +kernel
  have hmPower : L < (2 : ℕ) ^ m := (Nat.lt_of_succ_lt hLBits).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hePower : L < (11 : ℕ) ^ e := (by decide +kernel : L < 11 ^ 3722).trans_le
    (Nat.pow_le_pow_right (by decide) heLo)
  have hUG : U ⊆ G := by
    intro p hp
    rcases Finset.mem_insert.mp (hUD hp) with hpM | hpD
    · exact False.elim ((hUCut p hp).not_ge (hpM.symm ▸ hmPower.le))
    rcases Finset.mem_insert.mp hpD with hpE | hpG
    · exact False.elim ((hUCut p hp).not_ge (hpE.symm ▸ hePower.le))
    · exact hpG
  have hUT : U ⊆ T := hUG.trans hGT
  have hrBig : L < r := by
    apply Nat.lt_of_succ_lt_succ
    exact hLBits.trans_le (Nat.le_of_dvd (Nat.succ_pos r)
      ((pow_dvd_pow 2 (show 6405 ≤ padicValNat 2 (r + 1) by omega)).trans pow_padicValNat_dvd))
  have hyBig : L < y := hrBig.trans_le ((Nat.le_succ r).trans hrBefore)
  let V := G \ U
  let Z := V \ ({r, y} : Finset ℕ)
  have hVCard : V.card = 4 := by
    dsimp only [V]
    rw [Finset.card_sdiff_of_subset hUG, hGCard, hUCard]
  have hRY : ({r, y} : Finset ℕ) ⊆ V := Finset.insert_subset
    (Finset.mem_sdiff.mpr ⟨hrG, fun hp => (hUCut r hp).not_ge hrBig.le⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hyG, fun hp => (hUCut y hp).not_ge hyBig.le⟩))
  have hZCard : Z.card = 2 := by
    dsimp only [Z]
    rw [Finset.card_sdiff_of_subset hRY, hVCard, Finset.card_pair hrNeY]
  let I := S ∪ U
  have hIT : I ⊆ T := Finset.union_subset hST hUT
  have hSU : Disjoint S U := Finset.disjoint_left.mpr fun p hpS hpU =>
    (Finset.mem_filter.mp (hUG hpU)).2.not_ge (Finset.mem_filter.mp hpS).2
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have hIProd : (∏ p ∈ I, p) ≤ 10 ^ 3658 := calc
    _ = (∏ p ∈ S, p) * ∏ p ∈ U, p := Finset.prod_union hSU
    _ ≤ 10 ^ 284 * 10 ^ 3374 := Nat.mul_le_mul hSProd hUProd
    _ = _ := (pow_add (10 : ℕ) 284 3374).symm
  have hGap : 5 * 10 ^ 3658 < (2 : ℕ) ^ (s - 1) :=
    (by decide +kernel : 5 * 10 ^ 3658 < (2 : ℕ) ^ 13264).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨A, B, hAB, hALo, hBLo, _, _, ⟨cA, hcALe, hcAPos, hA⟩, ⟨cB, hcBLe, hcBPos, hB⟩⟩ :=
    normalized_sophie_binary_blocks hsOdd (by omega : 2503 ≤ s)
  change sophieMinus s = cA * A at hA
  change sophiePlus s = cB * B at hB
  have hXEq : X = A * B := by simpa only [X, hmEq] using hAB
  have hADX : A ∣ X := hXEq.symm ▸ dvd_mul_right A B
  have hBDX : B ∣ X := hXEq.symm ▸ dvd_mul_left B A
  have hCoprimeAB : A.Coprime B := coprime_of_mul_dvd_prime_product hPrimeT (hXEq ▸ hXDvd)
  let QA := T.filter (fun p => p ∣ A)
  let QB := T.filter (fun p => p ∣ B)
  have hQAProd : (∏ p ∈ QA, p) = A := prime_divisor_filter_product_eq hPrimeT (hADX.trans hXDvd)
  have hQBProd : (∏ p ∈ QB, p) = B := prime_divisor_filter_product_eq hPrimeT (hBDX.trans hXDvd)
  have hQAB : Disjoint QA QB := Finset.disjoint_left.mpr fun p hpA hpB =>
    (hPrimeT p (Finset.mem_of_mem_filter _ hpA)).coprime_iff_not_dvd.mp
      (hCoprimeAB.coprime_dvd_right (Finset.mem_filter.mp hpB).2).symm (Finset.mem_filter.mp hpA).2
  have outside_nonempty {a : ℕ} (ha : 2 ^ (s - 1) ≤ 5 * a)
      (hprod : (∏ p ∈ T.filter (fun p => p ∣ a), p) = a) :
      (T.filter (fun p => p ∣ a) \ I).Nonempty := by
    by_contra hNone
    have hSub : T.filter (fun p => p ∣ a) ⊆ I := by
      intro p hp
      by_contra hpOut
      exact hNone ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpOut⟩⟩
    have hCap : a ≤ 10 ^ 3658 := hprod ▸ ((Finset.prod_le_prod_of_subset_of_one_le' hSub
      (fun p hp _ => (hPrimeT p (hIT hp)).pos)).trans hIProd)
    exact hGap.not_ge (ha.trans (Nat.mul_le_mul_left 5 hCap))
  have outside_sub {a : ℕ} (ha : a ∣ X) : (T.filter (fun p => p ∣ a) \ I) ⊆ Z := by
    intro p hp
    obtain ⟨hpa, hpI⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpT, hpDvd⟩ := Finset.mem_filter.mp hpa
    have hpX : p ∣ X := hpDvd.trans ha
    have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge fun hpS =>
      hpI (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpT, hpS⟩))⟩
    have hpV : p ∈ V := Finset.mem_sdiff.mpr ⟨hpG, fun hpU => hpI (Finset.mem_union_right _ hpU)⟩
    refine Finset.mem_sdiff.mpr ⟨hpV, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hEq => hrNotX (hEq ▸ hpX), fun hEq => hyNotX (hEq ▸ hpX)⟩
  have hQACard : 0 < (QA \ I).card := Finset.card_pos.mpr (outside_nonempty hALo hQAProd)
  have hQBCard : 0 < (QB \ I).card := Finset.card_pos.mpr (outside_nonempty hBLo hQBProd)
  have hOutsideDisj : Disjoint (QA \ I) (QB \ I) :=
    hQAB.mono Finset.sdiff_subset Finset.sdiff_subset
  have hOutsideCard := Finset.card_le_card (Finset.union_subset (outside_sub hADX) (outside_sub hBDX))
  change ((QA \ I) ∪ (QB \ I)).card ≤ Z.card at hOutsideCard
  rw [Finset.card_union_of_disjoint hOutsideDisj, hZCard] at hOutsideCard
  obtain ⟨pA, hpA⟩ := Finset.card_eq_one.mp (by omega : (QA \ I).card = 1)
  obtain ⟨pB, hpB⟩ := Finset.card_eq_one.mp (by omega : (QB \ I).card = 1)
  have hAuB : Disjoint (QA ∩ U) (QB ∩ U) :=
    hQAB.mono Finset.inter_subset_left Finset.inter_subset_left
  have hUAB : (∏ p ∈ QA ∩ U, p) * ∏ p ∈ QB ∩ U, p ≤ 10 ^ 3374 := by
    rw [← Finset.prod_union hAuB]
    exact (Finset.prod_le_prod_of_subset_of_one_le'
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      (fun p hp _ => (hPrimeT p (hUT hp)).pos)).trans hUProd
  have hSmaller : (∏ p ∈ QA ∩ U, p) ≤ 10 ^ 1687 ∨ (∏ p ∈ QB ∩ U, p) ≤ 10 ^ 1687 := by
    by_contra! hLarge
    have hToo : (10 : ℕ) ^ 1687 * 10 ^ 1687 < (∏ p ∈ QA ∩ U, p) * ∏ p ∈ QB ∩ U, p :=
      (Nat.mul_lt_mul_of_pos_right hLarge.1 (Nat.pow_pos (by decide))).trans_le
        (Nat.mul_le_mul_left _ hLarge.2.le)
    rw [← pow_add (10 : ℕ) 1687 1687] at hToo
    exact hToo.not_ge hUAB
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  have hKProd : (∏ p ∈ K, p) ≤ 10 ^ 68 :=
    (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have cofactor {a c F p : ℕ} (ha : a ∣ X) (hc : 0 < c) (hcLe : c ≤ 5)
      (hF : F = c * a) (hRem : (T.filter (fun q => q ∣ a) \ I) = {p})
      (hSmall : (∏ q ∈ T.filter (fun q => q ∣ a) ∩ U, q) ≤ 10 ^ 1687) :
      p ∈ G ∧ p ∣ X ∧ ∃ d : ℕ, 0 < d ∧ d ≤ 5 * 10 ^ 1755 ∧ F = p * d := by
    let Q := T.filter (fun q => q ∣ a)
    let d := c * ∏ q ∈ Q ∩ I, q
    change Q \ I = {p} at hRem
    change (∏ q ∈ Q ∩ U, q) ≤ 10 ^ 1687 at hSmall
    have hpOut : p ∈ Q \ I := hRem ▸ Finset.mem_singleton_self p
    have hpZ := outside_sub ha hpOut
    have hpG : p ∈ G := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpZ).1).1
    have hpX : p ∣ X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpOut).1).2.trans ha
    have hQSplit : Q ∩ I = (Q ∩ S) ∪ (Q ∩ U) := by
      ext q
      simp only [I, Finset.mem_inter, Finset.mem_union]
      tauto
    have hQDisj : Disjoint (Q ∩ S) (Q ∩ U) :=
      hSU.mono Finset.inter_subset_right Finset.inter_subset_right
    have hQSK : Q ∩ S ⊆ K := by
      intro q hq
      obtain ⟨hqQ, hqS⟩ := Finset.mem_inter.mp hq
      exact Finset.mem_filter.mpr ⟨hqS, Or.inl (hRaw ((Finset.mem_filter.mp hqQ).2.trans ha))⟩
    have hQSBound : (∏ q ∈ Q ∩ S, q) ≤ 10 ^ 68 :=
      (Finset.prod_le_prod_of_subset_of_one_le' hQSK
        (fun q hq _ => (hPrimeT q (hST (Finset.mem_of_mem_filter _ hq))).pos)).trans hKProd
    have hdPos : 0 < d := Nat.mul_pos hc (Finset.prod_pos fun q hq =>
      (hPrimeT q (hIT (Finset.mem_inter.mp hq).2)).pos)
    have hdCap : d ≤ 5 * 10 ^ 1755 := calc
      _ = c * ((∏ q ∈ Q ∩ S, q) * ∏ q ∈ Q ∩ U, q) := by
        dsimp only [d]
        rw [hQSplit, Finset.prod_union hQDisj]
      _ ≤ 5 * (10 ^ 68 * 10 ^ 1687) := Nat.mul_le_mul hcLe (Nat.mul_le_mul hQSBound hSmall)
      _ = _ := by rw [← pow_add (10 : ℕ) 68 1687]
    refine ⟨hpG, hpX, d, hdPos, hdCap, ?_⟩
    have hQProd : (∏ q ∈ Q, q) = a := prime_divisor_filter_product_eq hPrimeT (ha.trans hXDvd)
    rw [hF, ← hQProd, ← Finset.prod_inter_mul_prod_sdiff Q I (fun q : ℕ => q),
      hRem, Finset.prod_singleton]
    dsimp only [d]
    ac_rfl
  obtain ⟨F, p, d, hSign, hpG, hpX, hdPos, hdCap, hFact⟩ :
      ∃ F p d : ℕ, (F = sophieMinus s ∨ F = sophiePlus s) ∧ p ∈ G ∧ p ∣ X ∧
        0 < d ∧ d ≤ 5 * 10 ^ 1755 ∧ F = p * d := by
    rcases hSmaller with hSmall | hSmall
    · obtain ⟨hp, hpX, d, hdPos, hdCap, hd⟩ := cofactor hADX hcAPos hcALe hA hpA hSmall
      exact ⟨sophieMinus s, pA, d, Or.inl rfl, hp, hpX, hdPos, hdCap, hd⟩
    · obtain ⟨hp, hpX, d, hdPos, hdCap, hd⟩ := cofactor hBDX hcBPos hcBLe hB hpB hSmall
      exact ⟨sophiePlus s, pB, d, Or.inr rfl, hp, hpX, hdPos, hdCap, hd⟩
  have hpT : p ∈ T := hGT hpG
  have hpRaw : p ∣ 2 ^ m + 1 := hRaw hpX
  have hpNotS : p ∉ S := fun hpS => (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  obtain ⟨_, _, hNoBinary, _⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 435) h hS hm4 he4 hb hCore
      (by change 12 * (435 + 6) ≤ m; omega)
  obtain ⟨_, _, _, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hFactorSmall (q : ℕ) (hqT : q ∈ T) (hqDiv : q ∣ p + 1) : q ∈ S := by
    have hqP := hTP hqT
    obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
    have hq11 := (Finset.mem_filter.mp hqP).2
    by_contra hqNotS
    have hqG : q ∈ G := Finset.mem_filter.mpr ⟨hqT, lt_of_not_ge fun hLe =>
      hqNotS (Finset.mem_filter.mpr ⟨hqT, hLe⟩)⟩
    have hqNoB : ¬ q ∣ 2 ^ m + 1 :=
      fun hd => hNoB q hqPrime hqTwo hq11 hd p (hTP hpT) hqDiv
    have hqNoE : ¬ q ∣ 1 + 11 ^ e :=
      fun hd => hNoE q hqPrime hqTwo hq11 hd p (hTP hpT) hqDiv
    have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG, hqNoB, hqNoE⟩
    have hqR : q = r := Finset.mem_singleton.mp (hNSet ▸ hqN)
    exact (hNoBinary r hrN (by omega : m / 3 - 435 ≤ padicValNat 2 (r + 1))
      p hpG (hqR ▸ hqDiv)) hpRaw
  obtain ⟨j, hjDvd, hjUpper⟩ := core45_seed_successor_shape_bound h hS hm4 he4 hb hCore
    hpT (Or.inl hpRaw) hST hpNotS hFactorSmall
  have hpUpper : p + 1 ≤ 2 * 11 ^ j * 10 ^ 478 := hjUpper.trans (calc
    _ ≤ 2 * 11 ^ j * (10 ^ 194 * 10 ^ 284) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSProd)
    _ = _ := by rw [← pow_add (10 : ℕ) 194 284])
  have hShift : F + d = d * (p + 1) := by rw [hFact, Nat.mul_add, mul_one, Nat.mul_comm d p]
  have hShiftCap : F + d ≤ 10 * 11 ^ j * 10 ^ 2233 := calc
    _ = d * (p + 1) := hShift
    _ ≤ (5 * 10 ^ 1755) * (2 * 11 ^ j * 10 ^ 478) := Nat.mul_le_mul hdCap hpUpper
    _ = (5 * 2) * 11 ^ j * (10 ^ 1755 * 10 ^ 478) := by ac_rfl
    _ = _ := by rw [← pow_add (10 : ℕ) 1755 478]
  have hFLo : (2 : ℕ) ^ 13264 ≤ F := by
    refine (Nat.pow_le_pow_right (by decide) (show 13264 ≤ s - 1 by omega)).trans ?_
    obtain ⟨hMinus, hPlus⟩ := raw_sophie_blocks_ge (show 3 ≤ s by omega)
    rcases hSign with hEq | hEq
    · rw [hEq]
      exact hMinus
    · rw [hEq]
      exact hPlus
  have hj : 1689 ≤ j := by
    by_contra! hjSmall
    have hUp := hShiftCap.trans (Nat.mul_le_mul_right (10 ^ 2233)
      (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (by omega : j ≤ 1688))))
    exact (by decide +kernel : 10 * 11 ^ 1688 * 10 ^ 2233 < (2 : ℕ) ^ 13264).not_ge
      ((hFLo.trans (Nat.le_add_right F d)).trans hUp)
  have hDvd : 11 ^ 1689 ∣ F + d := by
    rw [hShift]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow 11 hj).trans hjDvd) d
  exact ⟨F, d, hSign, hdPos, hdCap, hDvd⟩

#print axioms core45_far_one_nonseed_sophie_shift

end OMA.Erdos1052Z11FarOneNonseedSophiePrefix
