import Erdos1052Z11AbsorbedBinaryLinkRatio
import Erdos1052Z11N3ThreeTailConstants
import Erdos1052Z11SingleElevenThreeTailBound
import Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
import Erdos1052Z11Core45SixLargeSeedCases
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11FiveLargeBinarySupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoBinaryLinksElevenBoundsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11AbsorbedBinaryLinkRatio (absorbed_binary_link_ratio)
open OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
  (core45_six_large_three_nonseed_requires_eleven_link)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds
  (core45_six_large_at_twenty_bounds core45_six_large_at_twenty_binary_bound)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_six_large_at_twenty_small_product)
open OMA.Erdos1052Z11SixLargeAtTwentyBinaryRefinement (core45_far_six_large_at_twenty_binary_refinement)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio)
open OMA.Erdos1052Z11ReducedCoreBinaryCancellation (core45_reduced_num_dvd_379)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open OMA.Erdos1052Z11SingleElevenThreeTailBound
  (eleven_three_tail_cross_product_of_balance eleven_three_tail_bound_of_factored_den)
open OMA.Erdos1052Z11N3ThreeTailConstants
  (eleven_le_24190_of_factored_three_tail eleven_le_22130_of_factored_three_tail)
open private W weight_one from Erdos1052Z11Without240283
open private core45_den_le from Erdos1052Z11Core45ReducedDenominator
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2000

private theorem reorder_large_weights {u b e r : ℚ} :
    (b * e) * (u * r) = b * u * (e * r) := by ac_rfl

private theorem reorder_tail_weights {f s x b u q y r : ℚ} :
    (f * s * (x * b) * u) * (q * y * r) = (x * q) * ((b * u * (y * r)) * (f * s)) := by
  ac_rfl

/-- Absorb the large binary factors and the two large primes they supply,
leaving the eleven seed, its single large prime, and its recipient.
The remaining exponent of two in the known denominator is one plus
the successor valuation of that recipient. -/
theorem core45_three_denominator_model_of_two_binary_links_at_twenty {n b : ℕ}
    {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun x => x ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun x => x ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    let J := S.filter (fun x => x ∣ (1 + 11 ^ e) / 122)
    let s := ∏ x ∈ J, x
    let F := ∏ x ∈ C, W x
    let D := F.den * ∏ x ∈ S, x
    let Q := (11 : ℕ) ^ e
    let w (x : ℕ) := padicValNat 2 (x + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 3 →
      U ⊆ N → U.card = 2 → (∀ x ∈ U, ∃ p ∈ B, x ∣ p + 1) →
      ∃ r ∈ N \ U, ∃ y ∈ E, ∃ A : ℕ,
        0 < r ∧ 0 < y ∧ 0 < A ∧ 0 < D ∧ 0 < s ∧ s ≤ (∏ x ∈ S, x) ∧ r + 1 ≤ y ∧
        r ∣ y + 1 ∧ 1 + Q = 122 * (y * s) ∧ w r ≤ m - 382 ∧
        ((A : ℚ) / (↑(D * 2 ^ (w r + 1) : ℕ) : ℚ)) *
          ((((Q : ℚ) + 1) / (Q : ℚ)) * (((y : ℚ) + 1) / (y : ℚ)) *
            (((r : ℚ) + 1) / (r : ℚ))) = 2 := by
  intro P C T S G m e B E N J s F D Q w hCount hG hN hUN hU hLinks
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨ (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨ (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hB : B.card = 2 := by omega
  have hE : E.card = 1 := by omega
  obtain ⟨⟨y, hyE, r, hrN, hrDvd⟩, _⟩ :=
    core45_six_large_three_nonseed_requires_eleven_link h hS hm4 he4 hb hCore hCount hG hB hE hN
  change y ∈ E at hyE
  change r ∈ N at hrN
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hPrimeG (x : ℕ) (hx : x ∈ G) : x.Prime := (hP x (hGP hx)).1
  have hPrimeT (x : ℕ) (hx : x ∈ T) : x.Prime := (hP x (Finset.mem_sdiff.mp hx).1).1
  have hLarge (x : ℕ) (hx : x ∈ G) : 122 < x :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hx).2
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ x ∈ T, x at hXY
  change X.Coprime Y at hCoprime
  obtain ⟨hGPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hLarge hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hGPart
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hrP := hGP (hNG hrN)
  have hyP := hGP (Finset.mem_of_mem_filter _ hyE)
  obtain ⟨hrPrime, hrOdd⟩ := hP r hrP
  obtain ⟨hyPrime, hyOdd⟩ := hP y hyP
  have hrBelow : r + 1 ≤ y := by
    have hTwice := two_mul_le hrPrime hrOdd hyPrime hyOdd hrDvd
    have hLo := hrPrime.two_le
    omega
  have hrOut : r ∉ U := by
    intro hrU
    obtain ⟨p, hpB, hpLink⟩ := hLinks r hrU
    obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) hBalance
    have hEq := hUnique r hrPrime hrOdd (Finset.mem_filter.mp hrP).2
      p (hGP (hBG hpB)) y hyP hpLink hrDvd
    exact Finset.disjoint_left.mp hBE hpB (hEq.symm ▸ hyE)
  have hUR : Disjoint U {r} := Finset.disjoint_left.mpr fun x hxU hxR =>
    hrOut (Finset.mem_singleton.mp hxR ▸ hxU)
  have hNSet : U ∪ {r} = N := Finset.eq_of_subset_of_card_le
    (Finset.union_subset hUN (Finset.singleton_subset_iff.mpr hrN))
    (by rw [hN, Finset.card_union_of_disjoint hUR, hU, Finset.card_singleton])
  have hESet : E = {y} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hyE)
    (by rw [hE, Finset.card_singleton])).symm
  have hXProd := prime_divisor_filter_product_eq hPrimeT ((dvd_mul_right X Y).trans hXY)
  have hBSupport : B ⊆ T.filter (fun x => x ∣ X) := fun x hx => by
    obtain ⟨hxG, hxX⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hGT hxG, hxX⟩
  have hBX : (∏ x ∈ B, x) ∣ 2 ^ m + 1 := calc
    _ ∣ ∏ x ∈ T.filter (fun x => x ∣ X), x := Finset.prod_dvd_prod_of_subset _ _ id hBSupport
    _ = X := hXProd
    _ ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hUPrime (x : ℕ) (hx : x ∈ U) : x.Prime := hPrimeG x (hNG (hUN hx))
  have hULink : (∏ x ∈ U, x) ∣ ∏ x ∈ B, (x + 1) := by
    apply Finset.prod_primes_dvd _ (fun x hx => (hUPrime x hx).prime)
    intro x hx
    obtain ⟨p, hp, hLink⟩ := hLinks x hx
    exact hLink.trans (Finset.dvd_prod_of_mem (fun v => v + 1) hp)
  have hUCoprime : Nat.Coprime 2 (∏ x ∈ U, x) := Nat.Coprime.prod_right fun x hx =>
    (Nat.coprime_primes Nat.prime_two (hUPrime x hx)).mpr (by
      have hSize := hLarge x (hNG (hUN hx))
      omega)
  have hBEven (x : ℕ) (hx : x ∈ B) : 2 ∣ x + 1 := by
    have hxG := hBG hx
    have hxLarge := hLarge x hxG
    obtain ⟨k, hk⟩ := (hPrimeG x hxG).odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  let k := 379 + B.card + (∑ x ∈ S, w x) + (∑ x ∈ U, w x)
  have hM := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ x ∈ S, w x) + (G.card - N.card) + (∑ x ∈ N, w x) + 379 at hM
  rw [hG, hN, ← hNSet, Finset.sum_union hUR, Finset.sum_singleton] at hM
  have hMEq : m = k + w r + 1 := by
    dsimp only [k]
    rw [hB]
    omega
  -- The three seed primes contribute one binary factor each. Only the
  -- two binary seed primes occur in the absorbed binary successor product.
  have hK : k ≤ m := by omega
  have hWPos (x : ℕ) : 0 < W x := zero_lt_one.trans_le (weight_one x)
  have hFPos : 0 < F := Finset.prod_pos fun x _ => hWPos x
  have hSPos (x : ℕ) (hx : x ∈ S) : 0 < x := (hPrimeT x (hST hx)).pos
  have hBPos (x : ℕ) (hx : x ∈ B) : 0 < x := (hPrimeG x (hBG hx)).pos
  have hUPos (x : ℕ) (hx : x ∈ U) : 0 < x := (hUPrime x hx).pos
  obtain ⟨A, hAPos, hALink⟩ := absorbed_binary_link_ratio hFPos
    (core45_reduced_num_dvd_379 b hb) hSPos hBPos hUPos hBEven hBX hULink hUCoprime hK
  change F * (∏ x ∈ S, W x) * (W (2 ^ m) * ∏ x ∈ B, W x) * (∏ x ∈ U, W x) =
    (A : ℚ) / (↑(D * 2 ^ (m - k) : ℕ) : ℚ) at hALink
  rw [show m - k = w r + 1 by omega] at hALink
  have hDPos : 0 < D := Nat.mul_pos F.den_pos (Finset.prod_pos hSPos)
  have hsPos : 0 < s := Finset.prod_pos fun x hx => hSPos x (Finset.mem_of_mem_filter _ hx)
  have hsBound : s ≤ ∏ x ∈ S, x :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) fun x hx _ => hSPos x hx
  have hPart : S ∪ G = T := by
    ext x
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hYSupport : T.filter (fun x => x ∣ Y) = J ∪ E := by
    rw [← hPart, Finset.filter_union]
  have hJE : Disjoint J E := Finset.disjoint_left.mpr fun x hxJ hxE =>
    (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hxE)).2.not_ge
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hxJ)).2
  have hYProd := prime_divisor_filter_product_eq hPrimeT ((dvd_mul_left Y X).trans hXY)
  change (∏ x ∈ T.filter (fun x => x ∣ Y), x) = Y at hYProd
  rw [hYSupport, Finset.prod_union hJE, hESet, Finset.prod_singleton] at hYProd
  have h122 : 122 ∣ 1 + Q := by
    change 122 ∣ 1 + 11 ^ e
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hSeed : 1 + Q = 122 * (y * s) := calc
    _ = 122 * Y := (Nat.mul_div_cancel' h122).symm
    _ = _ := congrArg (122 * ·) (hYProd.symm.trans (Nat.mul_comm _ _))
  have hCS : Disjoint C S := Finset.disjoint_left.mpr fun x hxC hxS =>
    (Finset.mem_sdiff.mp (hST hxS)).2 hxC
  have hSplit : P \ (C ∪ S) = G := by
    ext x
    simp only [G, S, T, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, ← not_le]
    tauto
  have hGWeight : (∏ x ∈ G, W x) = (∏ x ∈ B, W x) * (∏ x ∈ U, W x) * (W y * W r) := by
    rw [hGPart, Finset.prod_union hBEN, Finset.prod_union hBE,
      hESet, Finset.prod_singleton, ← hNSet, Finset.prod_union hUR, Finset.prod_singleton]
    exact reorder_large_weights
  have hFold := Finset.prod_sdiff (f := W) (Finset.union_subset hCP hSP)
  rw [hSplit, Finset.prod_union hCS, hGWeight] at hFold
  have hAbundance := abundance_eq_of_balance hP hBalance
  change seedRatio m e * (∏ x ∈ P, W x) = 2 at hAbundance
  have hSeedWeight : W (2 ^ m) * W Q = seedRatio m e := by
    simp only [W, seedRatio, Q, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hSeedWeight, ← hFold] at hAbundance
  have hWeight (x : ℕ) (hx : 0 < x) : W x = ((x : ℚ) + 1) / (x : ℚ) := by
    have hxRat : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [W, add_div, div_self hxRat]
  refine ⟨r, Finset.mem_sdiff.mpr ⟨hrN, hrOut⟩, y, hyE, A, hrPrime.pos, hyPrime.pos, hAPos,
    hDPos, hsPos, hsBound, hrBelow, hrDvd, hSeed, by omega, ?_⟩
  rw [← hWeight Q (Nat.pow_pos (by decide)), ← hWeight y hyPrime.pos,
    ← hWeight r hrPrime.pos, ← hALink]
  exact reorder_tail_weights.trans hAbundance

/-- Two binary-supplied large nonseeds in the six-large profile leave a
smaller upper bound for the eleven exponent, with a sharper far bound. -/
theorem core45_eleven_bounds_of_two_binary_links_at_twenty {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun x => x ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 3 →
      U ⊆ N → U.card = 2 → (∀ x ∈ U, ∃ p ∈ B, x ∣ p + 1) →
      e ≤ 24190 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → e ≤ 22130) := by
  intro P T G m e B N hCount hG hN hUN hU hLinks
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun x => x ≤ 10 ^ 45)
  let J := S.filter (fun x => x ∣ (1 + 11 ^ e) / 122)
  let s := ∏ x ∈ J, x
  let F := ∏ x ∈ C, W x
  let D := F.den * ∏ x ∈ S, x
  let Q := (11 : ℕ) ^ e
  obtain ⟨r, _, y, _, A, hrPos, hyPos, hAPos, hDPos, hsPos, hsBound, hrBelow, _, hSeed,
    hwCap, hBalance⟩ := core45_three_denominator_model_of_two_binary_links_at_twenty
      h hS hm4 he4 hb hCore hCount hG hN hUN hU hLinks
  let w := padicValNat 2 (r + 1)
  let den := D * 2 ^ (w + 1)
  change 0 < D at hDPos
  change 0 < s at hsPos
  change s ≤ ∏ x ∈ S, x at hsBound
  change 1 + Q = 122 * (y * s) at hSeed
  change w ≤ m - 382 at hwCap
  change ((A : ℚ) / (den : ℚ)) *
    ((((Q : ℚ) + 1) / (Q : ℚ)) * (((y : ℚ) + 1) / (y : ℚ)) *
      (((r : ℚ) + 1) / (r : ℚ))) = 2 at hBalance
  have hdenPos : 0 < den := Nat.mul_pos hDPos (Nat.pow_pos Nat.zero_lt_two)
  have hQPos : 0 < Q := Nat.pow_pos (by decide)
  obtain ⟨k, hk⟩ := (pow_padicValNat_dvd : (2 : ℕ) ^ w ∣ r + 1)
  have hCross := eleven_three_tail_cross_product_of_balance hdenPos hQPos hyPos hrPos hSeed hBalance
  have hPow := eleven_three_tail_bound_of_factored_den hAPos hQPos hsPos hrBelow hSeed hCross
    (rfl : den = D * 2 ^ (w + 1)) (hk.trans (Nat.mul_comm _ _))
  have hDCap {M : ℕ} (hM : (∏ x ∈ S, x) ≤ M) : D ≤ 10 ^ 194 * M :=
    Nat.mul_le_mul (core45_den_le b hb) hM
  have hSmall : (∏ x ∈ S, x) ≤ 10 ^ 503 :=
    (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hmHi : m ≤ 77758 :=
    core45_six_large_at_twenty_binary_bound h hS hm4 he4 hb hCore hCount hG
  have hwHi : w ≤ 77376 := by omega
  have hDHi : D ≤ 10 ^ 697 := (hDCap hSmall).trans_eq (pow_add (10 : ℕ) 194 503).symm
  change e % 4 = 2 at he4
  refine ⟨eleven_le_24190_of_factored_three_tail he4 hwHi hDHi (hsBound.trans hSmall) hPow, ?_⟩
  intro hFar
  have hSmallFar : (∏ x ∈ S, x) ≤ 10 ^ 445 :=
    (core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hFar hCount hG).2
  have hmFar : m ≤ 71206 :=
    core45_far_six_large_at_twenty_binary_refinement h hS hm4 he4 hb hCore hFar hCount hG
  have hwFar : w ≤ 70824 := by omega
  have hDFar : D ≤ 10 ^ 639 := (hDCap hSmallFar).trans_eq (pow_add (10 : ℕ) 194 445).symm
  exact eleven_le_22130_of_factored_three_tail he4 hwFar hDFar (hsBound.trans hSmallFar) hPow

#print axioms core45_three_denominator_model_of_two_binary_links_at_twenty
#print axioms core45_eleven_bounds_of_two_binary_links_at_twenty

end OMA.Erdos1052Z11TwoBinaryLinksElevenBoundsAtTwenty
