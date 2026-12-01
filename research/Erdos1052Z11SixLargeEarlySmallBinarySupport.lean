import Erdos1052Z11Core45SixLargeSmallBinaryProduct
import Erdos1052Z11EarlyBinarySophieComposites
import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeEarlySmallBinarySupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeSmallBinaryProduct (core45_six_large_at_twenty_small_binary_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11EarlyBinarySophieComposites
  (early_binary_sophie_composite_blocks binary_sophie_plus_composite_at_3041)
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1000

/-- If both blocks exceed the small-support product, two large factors
leave exactly one large factor in each block. Each composite block
therefore contributes at least one further, small factor. -/
private theorem small_support_card_of_two_large_blocks {T : Finset ℕ} {L A C : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hProduct : A * C ∣ ∏ p ∈ T, p) :
    let S := T.filter (fun p => p ≤ L)
    let G := T.filter (fun p => L < p)
    let V := S.filter (fun p => p ∣ A * C)
    let B := G.filter (fun p => p ∣ A * C)
    B.card = 2 → (∏ p ∈ V, p) < A → (∏ p ∈ V, p) < C → ¬ A.Prime →
    1 ≤ V.card ∧ (¬ C.Prime → 2 ≤ V.card) := by
  intro S G V B hB hALarge hCLarge hAComposite
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hVT : V ⊆ T := (Finset.filter_subset _ _).trans hST
  have hCoprime := coprime_of_mul_dvd_prime_product hPrime hProduct
  have hBlockDisjoint (F : Finset ℕ) (hFT : F ⊆ T) :
      Disjoint (F.filter (fun p => p ∣ A)) (F.filter (fun p => p ∣ C)) := by
    apply Finset.disjoint_left.mpr
    intro p hpA hpC
    obtain ⟨hpF, hpDvdA⟩ := Finset.mem_filter.mp hpA
    exact ((hPrime p (hFT hpF)).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hpDvdA))
      (Finset.mem_filter.mp hpC).2
  have hLargeBlock {d : ℕ} (hd : d ∣ A * C) (hdLarge : (∏ p ∈ V, p) < d) :
      (G.filter (fun p => p ∣ d)).Nonempty := by
    obtain ⟨p, hp, hpDvd⟩ := exists_factor_outside_prefix hVT hPrime (hd.trans hProduct) hdLarge
    obtain ⟨hpT, hpV⟩ := Finset.mem_sdiff.mp hp
    have hpBig : L < p := lt_of_not_ge fun hpSmall =>
      hpV (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩, hpDvd.trans hd⟩)
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpBig⟩, hpDvd⟩⟩
  have hLift (F : Finset ℕ) {d : ℕ} (hd : d ∣ A * C) :
      F.filter (fun p => p ∣ d) ⊆ F.filter (fun p => p ∣ A * C) := fun p hp =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.trans hd⟩
  have hADvd : A ∣ A * C := dvd_mul_right A C
  have hCDvd : C ∣ A * C := dvd_mul_left C A
  have hALo := (hLargeBlock hADvd hALarge).card_pos
  have hCLo := (hLargeBlock hCDvd hCLarge).card_pos
  change 0 < (G.filter (fun p => p ∣ A)).card at hALo
  change 0 < (G.filter (fun p => p ∣ C)).card at hCLo
  have hSum : (G.filter (fun p => p ∣ A)).card + (G.filter (fun p => p ∣ C)).card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint (hBlockDisjoint G hGT), ← hB]
    exact Finset.card_le_card (Finset.union_subset (hLift G hADvd) (hLift G hCDvd))
  have hSmallBlock {d : ℕ} (hd : d ∣ A * C) (hdCard : (G.filter (fun p => p ∣ d)).card = 1)
      (hdComposite : ¬ d.Prime) : (S.filter (fun p => p ∣ d)).Nonempty := by
    by_contra hEmpty
    have hAllLarge : T.filter (fun p => p ∣ d) = G.filter (fun p => p ∣ d) := by
      apply Finset.Subset.antisymm _ (Finset.filter_subset_filter _ hGT)
      intro p hp
      obtain ⟨hpT, hpDvd⟩ := Finset.mem_filter.mp hp
      rcases le_or_gt p L with hpSmall | hpLarge
      · exact (hEmpty ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩, hpDvd⟩⟩).elim
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpLarge⟩, hpDvd⟩
    obtain ⟨p, hpEq⟩ := Finset.card_eq_one.mp hdCard
    have hpLarge : p ∈ G.filter (fun p => p ∣ d) := hpEq.symm ▸ Finset.mem_singleton_self p
    have hEq := prime_divisor_filter_product_eq hPrime (hd.trans hProduct)
    rw [hAllLarge, hpEq, Finset.prod_singleton] at hEq
    exact hdComposite (hEq ▸ hPrime p (hGT (Finset.mem_filter.mp hpLarge).1))
  have hSmallA := (hSmallBlock hADvd (by omega) hAComposite).card_pos
  refine ⟨hSmallA.trans_le (Finset.card_le_card (hLift S hADvd)), ?_⟩
  intro hCComposite
  have hSmallC := (hSmallBlock hCDvd (by omega) hCComposite).card_pos
  have hInV := Finset.card_le_card (Finset.union_subset (hLift S hADvd) (hLift S hCDvd))
  rw [Finset.card_union_of_disjoint (hBlockDisjoint S hST)] at hInV
  change (S.filter (fun p => p ∣ A)).card + (S.filter (fun p => p ∣ C)).card ≤ V.card at hInV
  omega

/-- The early binary rows force small prime factors in the normalized
binary seed, with both composite Sophie blocks contributing outside 3041. -/
theorem core45_six_large_early_small_binary_support {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let V := S.filter (fun p => p ∣ X)
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 20 → G.card = 6 → B.card = 2 →
    m / 2 ∈ ({2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) →
    1 ≤ V.card ∧ (m / 2 ≠ 3041 → 2 ≤ V.card) := by
  intro P T S G m X V B hCount hG hB hs
  change m % 4 = 2 at hm4
  have hmEq : 2 * (m / 2) = m := by omega
  have hCases : ∃ A C : ℕ, A * C = X ∧ 10 ^ 361 < A ∧ 10 ^ 361 < C ∧
      ¬ A.Prime ∧ (m / 2 ≠ 3041 → ¬ C.Prime) := by
    by_cases h3041 : m / 2 = 3041
    · obtain ⟨A, C, hProd, hALarge, hCLarge, hAComposite⟩ := binary_sophie_plus_composite_at_3041
      have hmExact : m = 6082 := by omega
      exact ⟨A, C, by simpa only [X, hmExact] using hProd, hALarge, hCLarge, hAComposite,
        fun hNe => (hNe h3041).elim⟩
    have hCatalog : m / 2 ∈
        ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)
    obtain ⟨A, C, hProd, hALarge, hCLarge, hAComposite, hCComposite⟩ :=
      early_binary_sophie_composite_blocks hCatalog h3041
    exact ⟨A, C, by simpa only [X, hmEq] using hProd, hALarge, hCLarge, hAComposite,
      fun _ => hCComposite⟩
  obtain ⟨A, C, hBlocks, hALarge, hCLarge, hAComposite, hCComposite⟩ := hCases
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  let Y := (1 + 11 ^ n.factorization 11) / 122
  have hXDvd : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X Y).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hVProd : (∏ p ∈ V, p) ≤ 10 ^ 360 :=
    (core45_six_large_at_twenty_small_binary_product h hS hm4 he4 hb hCore hCount hG).1
  have hVSmall : (∏ p ∈ V, p) < 10 ^ 361 := hVProd.trans_lt (by decide +kernel)
  have hCounts := small_support_card_of_two_large_blocks (L := 10 ^ 45) hPrime
    (hBlocks.symm ▸ hXDvd) (hBlocks.symm ▸ hB) (hBlocks.symm ▸ hVSmall.trans hALarge)
    (hBlocks.symm ▸ hVSmall.trans hCLarge) hAComposite
  rw [hBlocks] at hCounts
  exact ⟨hCounts.1, fun hNe => hCounts.2 (hCComposite hNe)⟩

#print axioms core45_six_large_early_small_binary_support

end OMA.Erdos1052Z11SixLargeEarlySmallBinarySupport
