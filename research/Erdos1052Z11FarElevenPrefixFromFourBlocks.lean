import Erdos1052Z11FarNineSmallExteriors
import Erdos1052Z11FarSixteenHalfIndexCounts
import Erdos1052Z11FarNineBinaryPrefixProduct
import Erdos1052Z11FarNoSixLargeExteriors
import Erdos1052Z11FarFourteenCompositeTenthBound
import Erdos1052Z11FarSquareTenthExterior
import Erdos1052Z11FiveBlocksLargeFactors
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11LargeNonseedAtSixteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarElevenPrefixFromFourBlocks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11FarNineBinaryPrefixProduct (core45_far_nine_prefix_with_binary_product_of_five_large)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (core45_large_nonseed_of_small_nine_prefix)
open OMA.Erdos1052Z11FiveBlocksLargeFactors (seed_blocks_force_large_factors)
open OMA.Erdos1052Z11FarNoSixLargeExteriors (core45_far_eleven_small_of_five_large_exteriors)
open OMA.Erdos1052Z11FarFourteenCompositeTenthBound (far_tenth_bound_of_tail_cap)
open OMA.Erdos1052Z11FarSquareTenthExterior (far_tail_cap_from_five_large)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private nine_short_primes_product_le from Erdos1052Z11FarSixteenHalfIndexCounts
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private lower_of_two_pow_dvd two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1000

private theorem five_large_exteriors_after_nine {n b K : ℕ} {A B : List ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 5 * 10 ^ 395 < a) (hBLarge : ∀ a ∈ B, 5 * 10 ^ 395 < a)
    (hLen : A.length + B.length = 4) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → U ⊆ T → U.card = 9 →
      (∀ p ∈ U, p < 180000000000000000000000000000) →
      1 ≤ K → K + 1 < 2 ^ 537 → (∏ p ∈ U, p) * K ^ 3 ≤ 5 * 10 ^ 395 →
    ∃ H ⊆ T, H.card = 5 ∧ ∀ p ∈ H, K ≤ p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let e := n.factorization 11
  change T.card ≤ 16 → U ⊆ T → _
  intro hCount hU hUCard hUSmall hK hK537 hProduct
  obtain ⟨r, hr, hrWeight, hrNoBinary, hrNoEleven⟩ :=
    core45_large_nonseed_of_small_nine_prefix h hS hm4 he4 hb hCore hCount hU hUCard hUSmall
  change r ∈ T \ U at hr
  have hrBig : K < r := lower_of_two_pow_dvd hK537 (two_pow_dvd_of_binary_weight hrWeight)
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  obtain ⟨hrT, hrU⟩ := Finset.mem_sdiff.mp hr
  let S := T.erase r
  have hUS : U ⊆ S := Finset.subset_erase.mpr ⟨hU, hrU⟩
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hPrime p (Finset.mem_of_mem_erase hp)
  have hOut : (S \ U).card ≤ 6 := by
    have hCard := Finset.card_sdiff_add_card_eq_card hUS
    have hErase : S.card + 1 = T.card := Finset.card_erase_add_one hrT
    omega
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hrA : ¬ r ∣ A.prod := fun hd =>
    hrNoBinary ((hAProd ▸ hd).trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hrB : ¬ r ∣ B.prod := fun hd =>
    hrNoEleven ((hBProd ▸ hd).trans (Nat.div_dvd_of_dvd h122))
  have hSDiv : (A ++ B).prod ∣ ∏ p ∈ S, p := by
    rw [List.prod_append]
    have hCoprime : (A.prod * B.prod).Coprime r :=
      ((hPrime r hrT).coprime_iff_not_dvd.mpr (fun hd =>
        ((hPrime r hrT).dvd_mul.mp hd).elim hrA hrB)).symm
    apply hCoprime.dvd_of_dvd_mul_left
    rw [show S = T.erase r from rfl, Finset.mul_prod_erase T (fun p : ℕ => p) hrT,
      hAProd, hBProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hLarge (d : ℕ) (hd : d ∈ A ++ B) : (∏ p ∈ U, p) * K ^ 3 < d :=
    hProduct.trans_lt ((List.mem_append.mp hd).elim (hALarge d) (hBLarge d))
  obtain ⟨H, hH, hHCard, hHBig⟩ := seed_blocks_force_large_factors (K := K) (k := 4) (n := 6)
    hUS hSPrime hOut (by simp [List.length_append, hLen]) hK hSDiv hLarge
  have hrH : r ∉ H := fun hrH => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hH hrH)).1).1 rfl
  have hHSub : H ⊆ T := fun p hp => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hH hp)).1
  refine ⟨insert r H, Finset.insert_subset hrT hHSub, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hrH, hHCard]
  · intro p hp
    exact (Finset.mem_insert.mp hp).elim (fun heq => heq ▸ hrBig.le)
      (fun hMem => (hHBig p hMem).le)

/-- The refined eleven-prime prefix also bounds the product of its binary seed divisors. -/
theorem core45_far_eleven_prefix_with_binary_product_from_four_blocks {n b : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 5 * 10 ^ 395 < a) (hBLarge : ∀ a ∈ B, 5 * 10 ^ 395 < a)
    (hLen : A.length + B.length = 4) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 →
    ∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 5 * 10 ^ 59) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 ∧ (∏ p ∈ U, p) ≤ 10 ^ 304 ∧
      (∏ p ∈ U.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5), p) ≤ 8 * 10 ^ 239 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨U, hU, hUCard, hUSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  have hProduct : (∏ p ∈ U, p) * (10 ^ 39) ^ 3 ≤ 5 * 10 ^ 395 :=
    (Nat.mul_le_mul_right _ (nine_short_primes_product_le hUCard hUSmall)).trans (by decide +kernel)
  obtain ⟨H, hH, hHCard, hHBig⟩ := five_large_exteriors_after_nine (K := 10 ^ 39)
    h hS hm4 he4 hb hCore hAProd hBProd hALarge hBLarge hLen hCount hU hUCard hUSmall
    (by decide +kernel) (by decide +kernel) hProduct
  obtain ⟨V, hV, hVCard, hVSmall, _, hVProduct, hVBinary⟩ :=
    core45_far_nine_prefix_with_binary_product_of_five_large
      h hS hm4 he4 hb hCore hAbsent hCount hH hHCard hHBig
  have hVShort (p : ℕ) (hp : p ∈ V) : p < 180000000000000000000000000000 :=
    (hVSmall p hp).trans_le (by decide +kernel)
  have hProduct' : (∏ p ∈ V, p) * (4 * 10 ^ 60) ^ 3 ≤ 5 * 10 ^ 395 :=
    (Nat.mul_le_mul_right _ hVProduct).trans (by decide +kernel)
  obtain ⟨G, hG, hGCard, hGBig⟩ := five_large_exteriors_after_nine (K := 4 * 10 ^ 60)
    h hS hm4 he4 hb hCore hAProd hBProd hALarge hBLarge hLen hCount hV hVCard hVShort
    (by decide +kernel) (by decide +kernel) hProduct'
  obtain ⟨W, hW, hWCard, hWSmall, hWWeight, hWProduct⟩ :=
    core45_far_eleven_small_of_five_large_exteriors h hS hm4 he4 hb hCore hAbsent
      hCount hG hGCard hGBig
  have hWDisj : Disjoint W G := Finset.disjoint_left.mpr fun p hpW hpG =>
    (hWSmall p hpW).not_ge ((by decide : 5 * 10 ^ 59 ≤ 4 * 10 ^ 60).trans (hGBig p hpG))
  have hUnion : W ∪ G = T :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hW hG) (by
      rw [Finset.card_union_of_disjoint hWDisj, hWCard, hGCard]
      exact hCount)
  have mem_of_small {p : ℕ} (hp : p ∈ T) (hpSmall : p < 4 * 10 ^ 60) : p ∈ W :=
    (Finset.mem_union.mp (hUnion.symm ▸ hp)).resolve_right
      (fun hpG => hpSmall.not_ge (hGBig p hpG))
  have hVSub : V ⊆ W := fun p hp =>
    mem_of_small (hV hp) ((hVSmall p hp).trans_le (by decide +kernel))
  obtain ⟨hP, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hCardLo : 10 ≤ T.card := by
    have hCard : W.card ≤ T.card := Finset.card_le_card hW
    rw [hWCard] at hCard
    exact (by decide : 10 ≤ 11).trans hCard
  have hTail := far_tail_cap_from_five_large hCP hCount hG hGCard
    (fun p hp => (by decide : (10 : ℕ) ^ 39 ≤ 4 * 10 ^ 60).trans (hGBig p hp))
  obtain ⟨Y, hY, hYCard, hYSmall, _⟩ :=
    far_tenth_bound_of_tail_cap h hS hm4 he4 hb hCore hAbsent hCardLo hTail
  obtain ⟨x, hxY, hxV⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show V.card < Y.card by omega)
  let D := W \ V
  have hxD : x ∈ D := Finset.mem_sdiff.mpr
    ⟨mem_of_small (hY hxY) ((hYSmall x hxY).trans_le (by decide +kernel)), hxV⟩
  have hDCard : D.card = 2 := by
    rw [show D = W \ V from rfl, Finset.card_sdiff_of_subset hVSub, hWCard, hVCard]
  have hDProd : (∏ p ∈ D, p) ≤ (52 * 10 ^ 28) * (5 * 10 ^ 59) := by
    rw [← Finset.mul_prod_erase D (fun p : ℕ => p) hxD]
    have hEraseCard : (D.erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hxD, hDCard]
    apply Nat.mul_le_mul (hYSmall x hxY).le
    calc
      _ ≤ ∏ _ ∈ D.erase x, (5 * 10 ^ 59 : ℕ) :=
        Finset.prod_le_prod' fun p hp =>
          (hWSmall p (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).1).le
      _ = _ := by simp [hEraseCard]
  let X := (2 ^ padicValNat 2 n + 1) / 5
  have hFilterSub : V.filter (fun p => p ∣ X) ⊆ W.filter (fun p => p ∣ X) :=
    Finset.filter_subset_filter _ hVSub
  have hFilterDiff : W.filter (fun p => p ∣ X) \ V.filter (fun p => p ∣ X) =
      D.filter (fun p => p ∣ X) := by
    ext p
    simp only [D, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpW, hpDvd⟩, hpV⟩
      exact ⟨⟨hpW, fun hp => hpV ⟨hp, hpDvd⟩⟩, hpDvd⟩
    · rintro ⟨⟨hpW, hpV⟩, hpDvd⟩
      exact ⟨⟨hpW, hpDvd⟩, fun hp => hpV hp.1⟩
  have hFilteredProd : (∏ p ∈ D.filter (fun p => p ∣ X), p) ≤ ∏ p ∈ D, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) (fun p _ => Nat.zero_le p)
    intro p hp _
    exact (hP p (Finset.mem_sdiff.mp (hW (Finset.mem_sdiff.mp hp).1)).1).1.pos
  have hBinaryProd : (∏ p ∈ W.filter (fun p => p ∣ X), p) ≤ 8 * 10 ^ 239 := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hFilterSub, hFilterDiff]
    exact (Nat.mul_le_mul (hFilteredProd.trans hDProd) hVBinary).trans (by decide +kernel)
  exact ⟨W, hW, hWCard, hWSmall, hWWeight, hWProduct, hBinaryProd⟩

/-- Four large seed blocks yield the certified bounds for eleven exterior primes. -/
theorem core45_far_eleven_prefix_from_four_blocks {n b : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 5 * 10 ^ 395 < a) (hBLarge : ∀ a ∈ B, 5 * 10 ^ 395 < a)
    (hLen : A.length + B.length = 4) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 →
    ∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 5 * 10 ^ 59) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 ∧ (∏ p ∈ U, p) ≤ 10 ^ 304 := by
  dsimp only
  intro hCount
  obtain ⟨U, hU, hUCard, hUSmall, hUWeight, hUProduct, _⟩ :=
    core45_far_eleven_prefix_with_binary_product_from_four_blocks
      h hS hm4 he4 hb hCore hAbsent hAProd hBProd hALarge hBLarge hLen hCount
  exact ⟨U, hU, hUCard, hUSmall, hUWeight, hUProduct⟩

end OMA.Erdos1052Z11FarElevenPrefixFromFourBlocks
