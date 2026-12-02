import Erdos1052Z11ThreeNonseedsBothBinarySuppliersAtTwenty
import Erdos1052Z11TwoBinaryLinksElevenBoundsAtTwenty
import Erdos1052Z11OneLargeBinarySuccessorSupport
import Erdos1052Z11Core45ElevenSuccessorShapeAtTwenty
import Erdos1052Z11EarlyTwoBinaryBlocksAtTwenty
import Erdos1052Z11ThreeSeedSuccessorSupportBudget
import Erdos1052Z11SophieLinkedBinaryGap
import Erdos1052Z11ElevenSuccessorBinaryGapThrough1954
import Erdos1052Z11ThreeSupplierPowerObstruction
import Erdos1052Z11SmallSeedWeightsOfExteriorPrefix
import Erdos1052Z11SeedFreePrefixAtTwenty
import Erdos1052Z11TwoSmallBinarySeedFactors
import Erdos1052Z11NearNineBinaryFreePrefixWithTenth
import Erdos1052Z11ElevenCatalogThrough2210AtTwenty
import Erdos1052Z11SmallElevenCofactor3100
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeSupplierClosureAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ThreeNonseedsBothBinarySuppliersAtTwenty
  (core45_three_nonseeds_distinct_binary_links_at_twenty)
open OMA.Erdos1052Z11TwoBinaryLinksElevenBoundsAtTwenty
  (core45_three_denominator_model_of_two_binary_links_at_twenty)
open OMA.Erdos1052Z11OneLargeBinarySuccessorSupport (core45_one_large_binary_successor_support)
open OMA.Erdos1052Z11Core45ElevenSuccessorShapeAtTwenty
  (core45_eleven_successor_shape_of_unique_large_divisor)
open OMA.Erdos1052Z11EarlyTwoBinaryBlocksAtTwenty (core45_early_two_binary_blocks_at_twenty)
open OMA.Erdos1052Z11ThreeSeedSuccessorSupportBudget (core45_three_seed_successor_support_budget)
open OMA.Erdos1052Z11SophieLinkedBinaryGap (binary_link_power_le_1024_of_sophie_block)
open OMA.Erdos1052Z11ElevenSuccessorBinaryGapThrough1954 (eleven_recipient_binary_power_le)
open OMA.Erdos1052Z11ThreeSupplierPowerObstruction (three_supplier_power_obstruction)
open OMA.Erdos1052Z11SmallSeedWeightsOfExteriorPrefix (core45_small_seed_weights_of_exterior_prefix_at_twenty)
open OMA.Erdos1052Z11SeedFreePrefixAtTwenty (core45_seed_free_prefix_at_twenty)
open OMA.Erdos1052Z11TwoSmallBinarySeedFactors (core45_two_small_binary_seed_factors_at_three_exponents)
open OMA.Erdos1052Z11NearNineBinaryFreePrefixWithTenth (core45_near_nine_binary_free_prefix_with_tenth)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_six_large_at_twenty_small_product)
open OMA.Erdos1052Z11ElevenCatalogThrough2210AtTwenty (eleven_seed_composite_at_catalog_exponent)
open OMA.Erdos1052Z11SmallElevenCofactor3100 (eleven_power_le_cofactor)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 5200

private theorem successor_multiplier_pos {p q k : ℕ} (h : p + 1 = q * k) : 0 < k := by
  apply Nat.pos_of_ne_zero
  intro hk
  rw [hk, Nat.mul_zero] at h
  omega

/-- The three large suppliers in the remaining exponent cases need more
binary successor weight than their disjoint odd factors can support. -/
theorem core45_three_supplier_residue_cases_impossible_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun z => ¬ z ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun z => 10 ^ 45 < z)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun z => ¬ z ∣ 2 ^ m + 1 ∧ ¬ z ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 3 →
      (m = 5314 ∨ m = 5318) → e ∈ ({1574, 1646, 1658, 1906, 1954} : Finset ℕ) → False := by
  intro P T G m e N hCount hG hN hm he
  let S := T.filter (fun z => z ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun z => z ∣ X)
  let E := G.filter (fun z => z ∣ Y)
  let L := S.filter (fun z => z ∣ X)
  let J := S.filter (fun z => z ∣ Y)
  let s := ∏ z ∈ J, z
  let w (z : ℕ) := padicValNat 2 (z + 1)
  obtain ⟨p, t, a, c, hpt, hBPair, hac, haN, hcN, haLink, hcLink⟩ :=
    core45_three_nonseeds_distinct_binary_links_at_twenty h hS hm4 he4 hb hCore hCount hG hN
  change B = {p, t} at hBPair
  change a ∈ N at haN
  change c ∈ N at hcN
  let U := ({a, c} : Finset ℕ)
  have hpB : p ∈ B := hBPair.symm ▸ Finset.mem_insert_self _ _
  have htB : t ∈ B := hBPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hB : B.card = 2 := by rw [hBPair, Finset.card_pair hpt]
  have hUN : U ⊆ N := Finset.insert_subset haN (Finset.singleton_subset_iff.mpr hcN)
  have hU : U.card = 2 := Finset.card_pair hac
  have hLinks : ∀ z ∈ U, ∃ x ∈ B, z ∣ x + 1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨p, hpB, haLink⟩
    · obtain rfl := Finset.mem_singleton.mp hz
      exact ⟨t, htB, hcLink⟩
  obtain ⟨r, hrNU, y, hyE, _, _, _, _, _, hsPos, _, _, hrLink, hSeed, hrW, _⟩ :=
    core45_three_denominator_model_of_two_binary_links_at_twenty h hS hm4 he4 hb hCore
      hCount hG hN hUN hU hLinks
  change r ∈ N \ U at hrNU
  change y ∈ E at hyE
  change 0 < s at hsPos
  change 1 + 11 ^ e = 122 * (y * s) at hSeed
  change w r ≤ m - 382 at hrW
  obtain ⟨hrN, hrOut⟩ := Finset.mem_sdiff.mp hrNU
  have hNSet : N = insert r U := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hrN hUN)
    rw [Finset.card_insert_of_notMem hrOut, hN, hU]
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hyG : y ∈ G := (Finset.mem_filter.mp hyE).1
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (z : ℕ) (hz : z ∈ G) : z.Prime := (hP z (hGP hz)).1
  have hBig (z : ℕ) (hz : z ∈ G) : 122 < z :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hz).2
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hBE : Disjoint B E := (large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime).2.1
  have hpy : p ≠ y := fun hp => (Finset.disjoint_left.mp hBE hpB (hp.symm ▸ hyE)).elim
  have hty : t ≠ y := fun ht => (Finset.disjoint_left.mp hBE htB (ht.symm ▸ hyE)).elim
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hNonseed (z x : ℕ) (hz : z ∈ G) (hx : x ∈ G) (hd : z ∣ x + 1) : z ∈ N := by
    have hzP := hGP hz
    obtain ⟨hzPrime, hzTwo⟩ := hP z hzP
    have hzEleven := (Finset.mem_filter.mp hzP).2
    exact Finset.mem_filter.mpr ⟨hz,
      fun hD => hNoBinary z hzPrime hzTwo hzEleven hD x (hGP hx) hd,
      fun hD => hNoEleven z hzPrime hzTwo hzEleven hD x (hGP hx) hd⟩
  have hSameSource (z x x' : ℕ) (hz : z ∈ G) (hx : x ∈ G) (hx' : x' ∈ G)
      (hd : z ∣ x + 1) (hd' : z ∣ x' + 1) : x = x' := by
    have hzP := hGP hz
    obtain ⟨hzPrime, hzTwo⟩ := hP z hzP
    exact hUnique z hzPrime hzTwo (Finset.mem_filter.mp hzP).2
      x (hGP hx) x' (hGP hx') hd hd'
  have hMember (z : ℕ) (hz : z ∈ N) : z = r ∨ z = a ∨ z = c := by
    rw [hNSet] at hz
    simpa only [U, Finset.mem_insert, Finset.mem_singleton] using hz
  have hOnlyA (z : ℕ) (hz : z ∈ G) (hd : z ∣ p + 1) : z = a := by
    rcases hMember z (hNonseed z p hz (hBG hpB) hd) with hr | ha | hc
    · subst z
      exact (hpy (hSameSource r p y hz (hBG hpB) hyG hd hrLink)).elim
    · exact ha
    · subst z
      exact (hpt (hSameSource c p t hz (hBG hpB) (hBG htB) hd hcLink)).elim
  have hOnlyC (z : ℕ) (hz : z ∈ G) (hd : z ∣ t + 1) : z = c := by
    rcases hMember z (hNonseed z t hz (hBG htB) hd) with hr | ha | hc
    · subst z
      exact (hty (hSameSource r t y hz (hBG htB) hyG hd hrLink)).elim
    · subst z
      exact (hpt (hSameSource a t p hz (hBG htB) (hBG hpB) hd haLink).symm).elim
    · exact hc
  have hOnlyR (z : ℕ) (hz : z ∈ G) (hd : z ∣ y + 1) : z = r := by
    rcases hMember z (hNonseed z y hz hyG hd) with hr | ha | hc
    · exact hr
    · subst z
      exact (hpy (hSameSource a y p hz hyG (hBG hpB) hd haLink).symm).elim
    · subst z
      exact (hty (hSameSource c y t hz hyG (hBG htB) hd hcLink).symm).elim

  obtain ⟨j₁, D₁, hD₁, hShape₁, hj₁⟩ := core45_one_large_binary_successor_support
    h hS hm4 he4 hb hCore (hBG hpB) (Finset.mem_filter.mp hpB).2 (hNG haN) haLink hOnlyA
  obtain ⟨j₂, D₂, hD₂, hShape₂, hj₂⟩ := core45_one_large_binary_successor_support
    h hS hm4 he4 hb hCore (hBG htB) (Finset.mem_filter.mp htB).2 (hNG hcN) hcLink hOnlyC
  obtain ⟨j₃, D₃, hD₃, hShape₃⟩ := core45_eleven_successor_shape_of_unique_large_divisor
    h hS hm4 he4 hb hCore (hNG hrN) hyE hrLink hOnlyR

  have hmCases : m = 5314 ∨ m = 5318 ∨ m = 7522 := hm.imp_right Or.inl
  obtain ⟨V, hVS, hVK, hNear, hFar⟩ := core45_seed_free_prefix_at_twenty
    h hS hm4 he4 hb hCore hCount hG hmCases
  obtain ⟨hCounts, hW⟩ := core45_small_seed_weights_of_exterior_prefix_at_twenty
    (U := V) h hS hm4 he4 hb hCore hCount hG hVS hVK hNear hFar
  change L.card + J.card ≤ 5 at hCounts
  change (∑ z ∈ S, w z) + 149 * (L.card + J.card) ≤ 1077 at hW
  have hL : 2 ≤ L.card := core45_two_small_binary_seed_factors_at_three_exponents
    h hS hm4 he4 hb hCore hmCases hB
  have heList : e ∈ ([1574, 1646, 1658, 1906, 1954] : List ℕ) := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] using he
  have hYComposite : ¬ Y.Prime := (eleven_seed_composite_at_catalog_exponent heList).2
  have hScale : 122 * (s * y) = 1 + 11 ^ e := by rw [Nat.mul_comm s y, ← hSeed]
  have hY : s * y = Y := by
    change s * y = (1 + 11 ^ e) / 122
    rw [← hScale, Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))]
  have hJ : 1 ≤ J.card := by
    by_contra! hJSmall
    have hEmpty : J = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsOne : s = 1 := by simp only [s, hEmpty, Finset.prod_empty]
    rw [hsOne, one_mul] at hY
    exact hYComposite (hY ▸ hPrimeG y hyG)
  have hJCap : J.card ≤ 3 := by omega
  have hs135 : s ≤ 10 ^ 135 := calc
    _ ≤ ∏ _z ∈ J, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _ hz =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    _ = 10 ^ (45 * J.card) := by rw [Finset.prod_const, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hWCap : (∑ z ∈ S, w z) ≤ 630 := by omega
  have hTotal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ z ∈ S, w z) + (G.card - N.card) + (∑ z ∈ N, w z) + 379 at hTotal
  rw [hG, hN, hNSet, Finset.sum_insert hrOut] at hTotal
  change m = (∑ z ∈ S, w z) + (6 - 3) + (w r + ∑ z ∈ ({a, c} : Finset ℕ), w z) + 379 at hTotal
  rw [Finset.sum_pair hac] at hTotal
  have hWLower : 4302 ≤ w a + w c + w r := by omega
  have hSCap : (∏ z ∈ S, z) ≤ 10 ^ 452 := by
    by_cases hClose : ∃ v ∈ closePrimes, v ∣ n
    · obtain ⟨v, hv, hvD⟩ := hClose
      obtain ⟨_, _, _, _, _, z, _, hzHi, hCap⟩ :=
        core45_near_nine_binary_free_prefix_with_tenth h hS hm4 he4 hb hCore hv hvD hm hCount hG
      exact hCap.trans ((Nat.mul_le_mul_right (10 ^ 414) hzHi).trans (by decide +kernel))
    · have hCap := (core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore
        (fun v hv hvD => hClose ⟨v, hv, hvD⟩) hCount hG).2
      exact hCap.trans (by decide +kernel)

  have hLHi : L.card ≤ 5 := by omega
  obtain ⟨negative, l₁, l₂, hBlock₁, hBlock₂, hLProd, hl₁, hl₂, _, _, hpVal, htVal⟩ :=
    core45_early_two_binary_blocks_at_twenty (p₁ := p) (p₂ := t)
      h hS hm4 he4 hb hCore hCount hG hm hpt hBPair hLHi
  have hDSub (A : Finset ℕ) (hA : A ⊆ free b ∪ (S \ L)) : A ⊆ free b ∪ S :=
    hA.trans (Finset.union_subset_union (Finset.Subset.refl _) Finset.sdiff_subset)
  obtain ⟨_, _, _, _, hProduct⟩ := core45_three_seed_successor_support_budget (cap := 452)
    h hS hm4 he4 hb hCore hpB htB hyE hpt
    (hDSub D₁ hD₁) hShape₁ (hDSub D₂ hD₂) hShape₂ hD₃ hShape₃ hSCap
  change (∏ z ∈ L, z) * s * (∏ z ∈ D₁, z) * (∏ z ∈ D₂, z) * (∏ z ∈ D₃, z) ≤ 10 ^ 644
    at hProduct
  rw [hLProd] at hProduct
  have hProd : l₁ * l₂ * s * (∏ z ∈ D₁, z) * (∏ z ∈ D₂, z) * (∏ z ∈ D₃, z) ≤ 10 ^ 646 :=
    hProduct.trans (by decide +kernel)
  have hSmall : 122 * s + 1 < (11 : ℕ) ^ e := by
    have hyLo : 3 ≤ y := (by decide : (3 : ℕ) ≤ 10 ^ 45).trans (Finset.mem_filter.mp hyG).2.le
    have hThree : 122 * (s * 3) ≤ 1 + 11 ^ e := by
      rw [← hScale]
      exact Nat.mul_le_mul_left 122 (Nat.mul_le_mul_left s hyLo)
    omega
  have hjDiv : (11 : ℕ) ^ j₃ ∣ y + 1 := by
    rw [hShape₃]
    exact (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hjCap := eleven_power_le_cofactor hScale hSmall hjDiv
  have hj₃Cap : j₃ ≤ 132 := by
    by_contra! hHigh
    have hLower : (11 : ℕ) ^ 133 ≤ 11 ^ j₃ :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hUpper : (11 : ℕ) ^ j₃ ≤ 122 * 10 ^ 135 + 1 :=
      hjCap.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs135) 1)
    exact (by decide +kernel : 122 * (10 : ℕ) ^ 135 + 1 < 11 ^ 133).not_ge (hLower.trans hUpper)
  have hVal : j₁ + j₂ + j₃ ≤ 564 := by omega

  change m % 4 = 2 at hm4
  have hBinaryWeight (z x : ℕ) (hz : z ∈ B) (hx : x ∈ N) (hxLink : x ∣ z + 1) :
      w x ≤ m / 4 + 5 := by
    by_contra! hToo
    change m / 4 + 5 < padicValNat 2 (x + 1) at hToo
    have hzRaw : z ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hz).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    exact high_weight_nonseed_supplier_not_binary hm4 (by omega)
      (hPrimeG x (hNG hx)).pos (hPrimeG z (hBG hz)) hxLink (by omega) hzRaw
  let k₁ := 2 * 11 ^ j₁ * ∏ z ∈ D₁, z
  let k₂ := 2 * 11 ^ j₂ * ∏ z ∈ D₂, z
  let k₃ := 2 * 11 ^ j₃ * ∏ z ∈ D₃, z
  have hLink₁ : p + 1 = a * k₁ := hShape₁
  have hLink₂ : t + 1 = c * k₂ := hShape₂
  have hLink₃ : y + 1 = r * k₃ := hShape₃.trans (by dsimp only [k₃]; ac_rfl)
  have h₁ : (2 : ℕ) ^ w a ≤ 2 ^ 10 * l₁ * k₁ :=
    binary_link_power_le_1024_of_sophie_block negative hm (by omega : 0 < l₁)
      (successor_multiplier_pos hLink₁) (hBlock₁.trans (Nat.mul_comm _ _)) hLink₁
      (hBinaryWeight p a hpB haN haLink) pow_padicValNat_dvd
  have h₂ : (2 : ℕ) ^ w c ≤ 2 ^ 10 * l₂ * k₂ :=
    binary_link_power_le_1024_of_sophie_block (!negative) hm (by omega : 0 < l₂)
      (successor_multiplier_pos hLink₂) (hBlock₂.trans (Nat.mul_comm _ _)) hLink₂
      (hBinaryWeight t c htB hcN hcLink) pow_padicValNat_dvd
  have h₃ : (2 : ℕ) ^ w r ≤ 2 ^ 17 * s * k₃ :=
    eleven_recipient_binary_power_le he (by omega : w r ≤ 4936) hsPos
      (successor_multiplier_pos hLink₃) hY hLink₃ pow_padicValNat_dvd
  exact three_supplier_power_obstruction h₁ h₂ h₃ rfl rfl rfl hVal hProd hWLower

#print axioms core45_three_supplier_residue_cases_impossible_at_twenty

end OMA.Erdos1052Z11ThreeSupplierClosureAtTwenty
