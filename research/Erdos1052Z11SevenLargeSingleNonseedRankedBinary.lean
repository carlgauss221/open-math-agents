import Erdos1052Z11BinaryBlockBoundedByPrefix
import Erdos1052Z11OrderedMixedDenominatorPrefix
import Erdos1052Z11SevenLargeSingleNonseedLowEleven
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11NearExactTwelveBinarySplit
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SevenLargeSingleNonseedRankedBinary

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeSingleNonseedLowEleven
  (core45_seven_large_single_nonseed_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11OrderedMixedDenominatorPrefix
  (exists_ordered_mixed_denominator_prefix_with_subset_product_of_card)
open OMA.Erdos1052Z11BinaryBlockBoundedByPrefix (binary_block_bounded_by_prefix)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 80000

/-- The prefix and the already nonbinary exteriors leave at most one
exterior binary factor outside the prefix. -/
theorem core45_binary_lt_with_nonbinary_outside_prefix_of_depth {n b L k cut d smallSeedBound : ℕ}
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
    let B := G.filter (fun p => p ∣ X)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    G.card = d + 3 → B.card ≤ k + 1 → (∏ p ∈ K, p) ≤ smallSeedBound → 0 < L → 5006 ≤ cut →
    5 * (smallSeedBound * L ^ (2 ^ d - 2 ^ (d - k))) < 2 ^ (2 * (cut / 4)) →
    ∀ U ⊆ G, (∀ V ⊆ U, (∏ p ∈ V, p) ≤ L ^ (2 ^ d - 2 ^ (d - V.card))) →
      ∀ Z ⊆ G \ U, d + 2 ≤ U.card + Z.card → (∀ p ∈ Z, p ∉ B) → m < cut := by
  intro P T S G m e X B K hG hBCount hKProd hL hCutLo hBlockCut U hUG hUProducts Z hZ hCount hZNotB
  by_contra! hm
  let Y := (1 + (11 : ℕ) ^ e) / 122
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hOne : ((G \ U) \ Z).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hZ, Finset.card_sdiff_of_subset hUG, hG]
    omega
  have hBOut : (B \ U).card ≤ 1 := by
    refine (Finset.card_le_card ?_).trans hOne
    intro p hp
    obtain ⟨hpB, hpU⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hpB).1, hpU⟩,
      fun hpZ => hZNotB p hpZ hpB⟩
  have hSeed : X * Y ∣ ∏ p ∈ T, p :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  obtain ⟨A₁, A₂, hBlocks, hA₁, hA₂, _, _⟩ :=
    binary_quotient_two_factor_bounds hm4 (by omega)
  change X = A₁ * A₂ at hBlocks
  have hAB : A₁ * A₂ ∣ ∏ p ∈ T, p := hBlocks ▸ (dvd_mul_right X Y).trans hSeed
  let bound := L ^ (2 ^ d - 2 ^ (d - k))
  have hAbove {a : ℕ} (ha : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * a) :
      smallSeedBound * bound < a := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5)
    exact (hBlockCut.trans_le (Nat.pow_le_pow_right (by decide) (by omega))).trans_le ha
  have hBelow : smallSeedBound ≤ smallSeedBound * bound := Nat.le_mul_of_pos_right _ (Nat.pow_pos hL)
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hpS hpG =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hPartition : S ∪ G = T := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with hpS | hpG
      · exact Finset.mem_of_mem_filter _ hpS
      · exact Finset.mem_of_mem_filter _ hpG
    · intro hp
      by_cases hpLe : p ≤ (10 : ℕ) ^ 45
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpLe⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, lt_of_not_ge hpLe⟩)
  have hSmall (a : ℕ) (ha : a ∣ A₁ * A₂) : (∏ p ∈ S.filter (fun p => p ∣ a), p) ≤ smallSeedBound := by
    have hSub : S.filter (fun p => p ∣ a) ⊆ K := by
      intro p hp
      obtain ⟨hpS, hpa⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpS, Or.inl ((hpa.trans (hBlocks.symm ▸ ha)).trans hRaw)⟩
    exact (Finset.prod_le_prod_of_subset_of_one_le' hSub
      (fun p hp _ => (hPrime p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).pos)).trans hKProd
  have hPrefix (V : Finset ℕ) (hVU : V ⊆ U) (hVCard : V.card ≤ k) : (∏ p ∈ V, p) ≤ bound :=
    (hUProducts V hVU).trans (Nat.pow_le_pow_right hL
      (Nat.sub_le_sub_left
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_left hVCard d)) (2 ^ d)))
  change (G.filter (fun p => p ∣ X)).card ≤ k + 1 at hBCount
  change ((G.filter (fun p => p ∣ X)) \ U).card ≤ 1 at hBOut
  rw [hBlocks] at hBCount hBOut
  rcases binary_block_bounded_by_prefix hPartition hSG hPrime hAB
    (hBelow.trans_lt (hAbove hA₁)) (hBelow.trans_lt (hAbove hA₂))
    hBCount hBOut hSmall hPrefix with hA | hB
  · exact (hAbove hA₁).not_ge hA
  · exact (hAbove hA₂).not_ge hB

/-- Six places occupied by the prefix or by nonbinary primes outside it
leave at most one large binary factor outside the prefix. -/
theorem core45_binary_lt_with_nonbinary_outside_prefix {n b L k cut : ℕ}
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
    let B := G.filter (fun p => p ∣ X)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    G.card = 7 → B.card ≤ k + 1 → (∏ p ∈ K, p) ≤ 10 ^ 180 → 0 < L → 5006 ≤ cut →
    5 * (10 ^ 180 * L ^ (16 - 2 ^ (4 - k))) < 2 ^ (2 * (cut / 4)) →
    ∀ U ⊆ G, (∀ V ⊆ U, (∏ p ∈ V, p) ≤ L ^ (16 - 2 ^ (4 - V.card))) →
      ∀ Z ⊆ G \ U, 6 ≤ U.card + Z.card → (∀ p ∈ Z, p ∉ B) → m < cut := by
  exact core45_binary_lt_with_nonbinary_outside_prefix_of_depth (L := L) (k := k) (cut := cut)
    (d := 4) (smallSeedBound := 10 ^ 180) h hS hm4 he4 hb hCore

/-- The ranked prefix excludes both normalized seed denominators and
allows two nonbinary exteriors to occupy positions outside it. -/
theorem core45_binary_lt_of_ranked_prefix_of_depth {n b M L k cut d smallSeedBound : ℕ}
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
    let B := G.filter (fun p => p ∣ X)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    G.card = d + 3 → B.card ≤ k + 1 → (∏ p ∈ S, p) ≤ M → (∏ p ∈ K, p) ≤ smallSeedBound →
    2 * (2 ^ (d + 5) - 1) * (10 ^ 194 * M) < L → L ^ (2 ^ (d - 1)) ≤ 11 ^ e →
    L ^ (2 ^ (d - 1)) ≤ (2 : ℕ) ^ cut → 5006 ≤ cut →
    5 * (smallSeedBound * L ^ (2 ^ d - 2 ^ (d - k))) < 2 ^ (2 * (cut / 4)) →
    (∀ U : Finset ℕ, U.card = d → (∀ p ∈ U, p < L ^ (2 ^ (d - 1))) →
      (∀ p ∈ U, ∀ q ∈ G \ U, p < q) →
      (∀ V ⊆ U, (∏ p ∈ V, p) ≤ L ^ (2 ^ d - 2 ^ (d - V.card))) →
      cut ≤ m → ∃ Z ⊆ G \ U, Z.card = 2 ∧ ∀ p ∈ Z, p ∉ B) →
    m < cut := by
  intro P T S G m e X B K hG hBCount hSProd hKProd hScale hQCut hTwoCut hCutLo hBlockCut hOutside
  by_contra! hm
  let C := coreWith2179742219647188991 b
  let R := ∏ p ∈ C ∪ S, W p
  let Q := (11 : ℕ) ^ e
  let D := insert (2 ^ m) (insert Q G)
  obtain ⟨hDSize, hDPos, hRPos, hDen, hBal⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D.card = G.card + 2 at hDSize
  change R.den ≤ 10 ^ 194 * M at hDen
  have hDCard : D.card = d + 5 := by rw [hDSize, hG, add_assoc]
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  have hLocalScale : 2 * (2 ^ (d + 5) - 1) * R.den < L :=
    (Nat.mul_le_mul_left _ hDen).trans_lt hScale
  obtain ⟨U, hUD, hUCard, hUSmall, hUOrder, hUProducts⟩ :=
    exists_ordered_mixed_denominator_prefix_with_subset_product_of_card (d := d + 5) (k := d)
      hDCard.le (by omega) hDPos hRPos hLocalScale hBal
  have hBigBinary := hTwoCut.trans (Nat.pow_le_pow_right Nat.zero_lt_two hm)
  have hUG : U ⊆ G := by
    intro p hp
    rcases Finset.mem_insert.mp (hUD hp) with hTwo | hRest
    · exact ((hUSmall p hp).not_ge (hTwo.symm ▸ hBigBinary)).elim
    · rcases Finset.mem_insert.mp hRest with hQ | hpG
      · exact ((hUSmall p hp).not_ge (hQ.symm ▸ hQCut)).elim
      · exact hpG
  have hOrder (p : ℕ) (hp : p ∈ U) (q : ℕ) (hq : q ∈ G \ U) : p < q := by
    obtain ⟨hqG, hqU⟩ := Finset.mem_sdiff.mp hq
    exact hUOrder p hp q (Finset.mem_sdiff.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqG), hqU⟩)
  obtain ⟨Z, hZ, hZCard, hZNotB⟩ := hOutside U hUCard hUSmall hOrder hUProducts hm
  exact (core45_binary_lt_with_nonbinary_outside_prefix_of_depth (d := d) h hS hm4 he4 hb hCore
    hG hBCount hKProd hL hCutLo hBlockCut U hUG hUProducts Z hZ
    (by omega) hZNotB).not_ge hm

/-- Two nonbinary exteriors outside the four bounded ranks leave
at most one large binary factor outside those ranks. -/
theorem core45_binary_lt_of_ranked_prefix {n b M L k cut : ℕ}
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
    let B := G.filter (fun p => p ∣ X)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    G.card = 7 → B.card ≤ k + 1 → (∏ p ∈ S, p) ≤ M → (∏ p ∈ K, p) ≤ 10 ^ 180 →
    1022 * (10 ^ 194 * M) < L → L ^ 8 ≤ 11 ^ e → L ^ 8 ≤ (2 : ℕ) ^ cut → 5006 ≤ cut →
    5 * (10 ^ 180 * L ^ (16 - 2 ^ (4 - k))) < 2 ^ (2 * (cut / 4)) →
    (∀ U : Finset ℕ, (∀ p ∈ U, p < L ^ 8) → (∀ p ∈ U, ∀ q ∈ G \ U, p < q) →
      (∀ V ⊆ U, (∏ p ∈ V, p) ≤ L ^ (16 - 2 ^ (4 - V.card))) →
      cut ≤ m → ∃ Z ⊆ G \ U, Z.card = 2 ∧ ∀ p ∈ Z, p ∉ B) →
    m < cut := by
  intro P T S G m e X B K hG hBCount hSProd hKProd hScale hQCut hTwoCut hCutLo hBlockCut hOutside
  exact core45_binary_lt_of_ranked_prefix_of_depth (M := M) (L := L) (k := k) (cut := cut)
    (d := 4) (smallSeedBound := 10 ^ 180) h hS hm4 he4 hb hCore
    hG hBCount hSProd hKProd hScale hQCut hTwoCut hCutLo hBlockCut
    (fun U _ hUSmall hOrder hUProducts hm => hOutside U hUSmall hOrder hUProducts hm)

/-- The unique nonseed and its eleven supplier occupy two of the three large
exterior places outside the first four mixed denominator ranks. -/
theorem core45_single_nonseed_binary_lt_of_ranked_prefix {n b M L smallWeight k cut : ℕ}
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
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card = 1 → B.card ≤ k + 1 →
    (∏ p ∈ S, p) ≤ M → (∏ p ∈ K, p) ≤ 10 ^ 180 →
    (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ smallWeight →
    1022 * (10 ^ 194 * M) < L → L ^ 8 ≤ 11 ^ e →
    L ^ 8 < (2 : ℕ) ^ (cut - (385 + smallWeight)) → 5006 ≤ cut →
    5 * (10 ^ 180 * L ^ (16 - 2 ^ (4 - k))) < 2 ^ (2 * (cut / 4)) →
    m < cut := by
  intro P T S G m e X B N K hCount hG hN hBCount hSProd hKProd hW hScale hQCut hPowCut hCutLo hBlockCut
  have hTwoCut : L ^ 8 ≤ (2 : ℕ) ^ cut := hPowCut.le.trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le _ _))
  refine core45_binary_lt_of_ranked_prefix h hS hm4 he4 hb hCore hG hBCount
    hSProd hKProd hScale hQCut hTwoCut hCutLo hBlockCut ?_
  intro U hUSmall _ _ hm
  let Y := (1 + (11 : ℕ) ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨r, hrN, q, hqE, hOrdered, _, _, hSplit, _⟩ :=
    core45_seven_large_single_nonseed_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount hG hN
  change r ∈ N at hrN
  change q ∈ E at hqE
  change m = 385 + (∑ p ∈ S, w p) + w r at hSplit
  change (∑ p ∈ S, w p) ≤ smallWeight at hW
  have hrG := (Finset.mem_filter.mp hrN).1
  have hqG := (Finset.mem_filter.mp hqE).1
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqG).1).1))
  have hLargeR : L ^ 8 < r + 1 := calc
    _ < (2 : ℕ) ^ (cut - (385 + smallWeight)) := hPowCut
    _ ≤ 2 ^ w r := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd
  have hrOut : r ∈ G \ U := Finset.mem_sdiff.mpr ⟨hrG,
    fun hrU => hLargeR.not_ge (hUSmall r hrU)⟩
  have hqOut : q ∈ G \ U := Finset.mem_sdiff.mpr ⟨hqG,
    fun hqU => (hLargeR.trans_le hOrdered).not_ge (hUSmall q hqU).le⟩
  have hPair : ({r, q} : Finset ℕ) ⊆ G \ U :=
    Finset.insert_subset hrOut (Finset.singleton_subset_iff.mpr hqOut)
  have hrq : r ≠ q := by omega
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change Nat.Coprime X Y at hCoprime
  have hRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hrNotB : r ∉ B := fun hrB =>
    (Finset.mem_filter.mp hrN).2.1 ((Finset.mem_filter.mp hrB).2.trans hRaw)
  have hqNotB : q ∉ B := fun hqB =>
    (hqPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left (Finset.mem_filter.mp hqB).2))
      (Finset.mem_filter.mp hqE).2
  refine ⟨{r, q}, hPair, Finset.card_pair hrq, ?_⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact hrNotB
  · exact (Finset.mem_singleton.mp hp).symm ▸ hqNotB

#print axioms core45_binary_lt_with_nonbinary_outside_prefix_of_depth
#print axioms core45_binary_lt_of_ranked_prefix_of_depth
#print axioms core45_binary_lt_with_nonbinary_outside_prefix
#print axioms core45_binary_lt_of_ranked_prefix
#print axioms core45_single_nonseed_binary_lt_of_ranked_prefix

end OMA.Erdos1052Z11SevenLargeSingleNonseedRankedBinary
