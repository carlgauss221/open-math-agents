import Erdos1052Z11SevenLargeTwoNonseedsBinaryCapsAtTwenty
import Erdos1052Z11NonseedWeightOneBinarySupplier
import Erdos1052Z11ThreeNonseedWeightsWithBinarySuppliers
import Erdos1052Z11HighWeightNonseedSuppliers
import Erdos1052Z11NearExactTwelveBinarySplit

namespace OMA.Erdos1052Z11SevenLargeThreeNonseedsLowEleven

open scoped BigOperators
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11SevenLargeHighElevenBinaryCaps
  (core45_seven_large_high_eleven_binary_caps_at_twenty sevenLargeHighElevenBinaryCap)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11NonseedWeightOneBinarySupplier (nonseed_weight_le_of_one_binary_supplier)
open OMA.Erdos1052Z11ThreeNonseedWeightsWithBinarySuppliers (three_nonseed_weight_le_of_many_binary_suppliers)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty (core45_far_seven_large_small_seed_support_at_twenty)
open OMA.Erdos1052Z11NearSevenLargeSmallSeedWeightAtTwenty (core45_near_seven_large_small_seed_weight_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 80000

/-- Three large nonseeds have bounded total binary weight when the eleven seed
is small. With one terminal binary supplier use the product of the suppliers.
With at least two, at most one nonseed needs an eleven or an internal supplier. -/
theorem core45_three_nonseed_weight_le_of_eleven_seed_bound {n b ell : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    N.card = 3 → Y < 2 ^ (ell + 1) →
      (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ max (m / 2 + 9 + ell) (m / 2 + m / 4 + 14) := by
  intro P T G m e Y N hN hY
  classical
  let X := (2 ^ m + 1) / 5
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change (∑ p ∈ N, w p) ≤ _
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmLo : 5314 ≤ m := by
    have hHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    omega
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (Finset.mem_filter.mp hp).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : 122 ≤ (10 : ℕ) ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hPrimeN (p : ℕ) (hp : p ∈ N) : p.Prime ∧ p ≠ 2 := by
    have hpG := (Finset.mem_filter.mp hp).1
    have hpBig := hBig p hpG
    exact ⟨hPrimeG p hpG, by omega⟩
  obtain ⟨hSeeds, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hSeeds
  change Nat.Coprime X Y at hCoprime
  obtain ⟨hPart, hBE, _, _⟩ := large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hEPos (p : ℕ) (hp : p ∈ E) : 0 < p := (hPrimeG p (Finset.mem_filter.mp hp).1).pos
  have hYDiv : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hSeeds
  have hYProd := prime_divisor_filter_product_eq hPrimeT hYDiv
  have hEProd : (∏ p ∈ E, p) ≤ Y := by
    rw [← hYProd]
    exact Finset.prod_le_prod_of_subset_of_one_le'
      (fun p hp => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩)
      (fun p hp _ => (hPrimeT p (Finset.mem_filter.mp hp).1).pos)
  have hYPos : 0 < Y := Nat.div_pos
    ((by decide : (122 : ℕ) ≤ 1 + 11 ^ 2).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) 1)) (by decide)
  have hRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  obtain ⟨A₁, A₂, hBlocks, hA₁Lo, hA₂Lo, hA₁Hi, hA₂Hi, _, _⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega)
  change 2 ^ m + 1 = A₁ * A₂ at hBlocks
  have hBinarySucc (p : ℕ) (hp : p ∈ B) : p + 1 ≤ (2 : ℕ) ^ (m / 2 + 1) := by
    have hpPrime := hPrimeG p (Finset.mem_filter.mp hp).1
    have hDvd : p ∣ A₁ * A₂ := hBlocks ▸ (Finset.mem_filter.mp hp).2.trans hRaw
    have hpLe : p ≤ (2 : ℕ) ^ (m / 2 + 1) := by
      rcases hpPrime.dvd_mul.mp hDvd with hd | hd
      · exact (Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hA₁Lo) hd).trans hA₁Hi
      · exact (Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hA₂Lo) hd).trans hA₂Hi
    exact hpLe.lt_of_ne (by
      intro hEq
      have hPowPrime : ((2 : ℕ) ^ (m / 2 + 1)).Prime := hEq ▸ hpPrime
      have hExp := ((Nat.Prime.pow_eq_iff (a := 2) (k := m / 2 + 1) hPowPrime).mp rfl).2
      omega)
  have hNext (p : ℕ) (hp : p ∈ N) : ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1 :=
    core45_large_nonseed_has_successor_supplier h hS hb hCore hp
  let source (p : ℕ) := if hp : p ∈ N then Classical.choose (hNext p hp) else 0
  have hChosen (p : ℕ) (hp : p ∈ N) : source p ∈ G ∧ p + 1 ≤ source p ∧ p ∣ source p + 1 := by
    simpa only [source, dif_pos hp] using Classical.choose_spec (hNext p hp)
  have hSource (p : ℕ) (hp : p ∈ N) : source p ∈ N ∪ B ∪ E := by
    have hMem := (hChosen p hp).1
    rw [hPart] at hMem
    simp only [Finset.mem_union] at hMem ⊢
    tauto
  let receivers := (N.image source \ N) ∩ B
  by_cases hOne : receivers.card ≤ 1
  · have hSum := nonseed_weight_le_of_one_binary_supplier hPrimeN
      (fun p hp => ⟨hSource p hp, (hChosen p hp).2.2⟩) hBE hOne hBinarySucc hEProd hEPos hY
    change (∑ p ∈ N, w p) ≤ m / 2 + 1 + 2 * N.card + ell at hSum
    exact hSum.trans ((show m / 2 + 1 + 2 * N.card + ell ≤ m / 2 + 9 + ell by omega).trans
      (le_max_left _ _))
  let direct := N.filter (fun p => source p ∈ B)
  have hImage : receivers ⊆ direct.image source := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq).1).1
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpq.symm ▸ (Finset.mem_inter.mp hq).2⟩, hpq⟩
  have hDirect : 2 ≤ direct.card :=
    (show 2 ≤ receivers.card by omega).trans ((Finset.card_le_card hImage).trans Finset.card_image_le)
  have hPow (p : ℕ) : (2 : ℕ) ^ w p ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd
  have hLight (p : ℕ) (hp : p ∈ N) (hpB : source p ∈ B) : w p ≤ m / 4 + 5 := by
    by_contra! hHeavy
    exact high_weight_nonseed_supplier_not_binary hm4 (by omega)
      (hPrimeN p hp).1.pos (hPrimeG _ (hChosen p hp).1) (hChosen p hp).2.2
      (show m / 4 + 6 ≤ w p by omega) ((Finset.mem_filter.mp hpB).2.trans hRaw)
  have hEleven (p : ℕ) (hp : p ∈ N) (hpE : source p ∈ E) : w p ≤ ell := by
    by_contra! hAbove
    have hSize := ((hPow p).trans (hChosen p hp).2.1).trans
      (Nat.le_of_dvd hYPos (Finset.mem_filter.mp hpE).2)
    exact hY.not_ge ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans hSize)
  have hPair (p : ℕ) (hp : p ∈ N) (q : ℕ) (hq : q ∈ N)
      (hpq : source p = q) (hqB : source q ∈ B) : w p + w q ≤ m / 2 + 2 := by
    have hpDvd := hpq ▸ (hChosen p hp).2.2
    have hNoTwo : ¬ p ∣ 2 := by
      intro hd
      exact (hPrimeN p hp).2 ((Nat.prime_dvd_prime_iff_eq (hPrimeN p hp).1 Nat.prime_two).mp hd)
    have hCoprime := ((hPrimeN p hp).1.coprime_iff_not_dvd.mpr hNoTwo).pow_right (w q)
    have hDiv : 2 ^ w q * p ∣ q + 1 :=
      hCoprime.symm.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd hpDvd
    have hQSize := (hChosen q hq).2.1.trans ((Nat.le_succ _).trans (hBinarySucc _ hqB))
    have hPairPower : (2 : ℕ) ^ (w p + w q) ≤ 2 ^ (m / 2 + 2) := calc
      _ = 2 ^ w p * 2 ^ w q := pow_add _ _ _
      _ ≤ (2 * p) * 2 ^ w q := Nat.mul_le_mul_right _
        ((hPow p).trans (by have hPos := (hPrimeN p hp).1.pos; omega))
      _ = 2 * (2 ^ w q * p) := by ac_rfl
      _ ≤ 2 * (q + 1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos _) hDiv)
      _ ≤ 2 * 2 ^ (m / 2 + 1) := Nat.mul_le_mul_left _ hQSize
      _ = _ := (pow_succ' (2 : ℕ) (m / 2 + 1)).symm
    by_contra! hAbove
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hAbove).not_ge hPairPower
  have hSum := three_nonseed_weight_le_of_many_binary_suppliers source w hN
    (fun p hp => ⟨by have hAfter := (hChosen p hp).2.1; omega, hSource p hp⟩)
    hDirect hLight hEleven hPair
  apply hSum.trans
  apply max_le
  · exact (show 3 * (m / 4 + 5) ≤ m / 2 + m / 4 + 14 by omega).trans (le_max_right _ _)
  · apply max_le
    · exact (show 2 * (m / 4 + 5) + ell ≤ m / 2 + 9 + ell by omega).trans (le_max_left _ _)
    · exact (show (m / 4 + 5) + (m / 2 + 2) ≤ m / 2 + m / 4 + 14 by omega).trans (le_max_right _ _)

/-- Three large nonseeds reduce the binary exponent in the low eleven windows. -/
theorem core45_seven_large_three_nonseeds_binary_caps_at_low_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card = 3 →
      (e < 4634 → m ≤ 35310) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e < 4590 → m ≤ 34746) := by
  intro P T G m e N hCount hG hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  let Y := (1 + 11 ^ e) / 122
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hSplit
  rw [hG, hN] at hSplit
  have hNumerical {cap ell : ℕ} (he : e ≤ cap)
      (hLimit : (1 + (11 : ℕ) ^ cap) / 122 < 2 ^ (ell + 1)) :
      m ≤ 383 + W + (m / 2 + 9 + ell) ∨ m ≤ 383 + W + (m / 2 + m / 4 + 14) := by
    have hY : Y < 2 ^ (ell + 1) :=
      (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he) 1)).trans_lt hLimit
    have hWeight := core45_three_nonseed_weight_le_of_eleven_seed_bound h hS hm4 he4 hb hCore hN hY
    change (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ max (m / 2 + 9 + ell) (m / 2 + m / 4 + 14) at hWeight
    rcases le_total (m / 2 + 9 + ell) (m / 2 + m / 4 + 14) with hLe | hLe
    · rw [max_eq_right hLe] at hWeight
      exact Or.inr (by omega)
    · rw [max_eq_left hLe] at hWeight
      exact Or.inl (by omega)
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : W ≤ 1124 :=
    (Nat.le_add_right _ _).trans (core45_far_seven_large_small_seed_support_at_twenty
      h hS hm4 he4 hb hCore hAbsent hCount hG).2.2.1
  refine ⟨?_, ?_⟩
  · intro he
    have hNear : W ≤ 1254 := by
      by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
      · obtain ⟨c, hc, hcD⟩ := hClose
        exact (Nat.le_add_right _ _).trans (core45_near_seven_large_small_seed_weight_at_twenty
          h hS hm4 he4 hb hCore hc hcD hCount hG)
      · exact (hFar fun c hc hcD => hClose ⟨c, hc, hcD⟩).trans (by decide)
    have hCap := hNumerical (cap := 4630) (ell := 16010) (by omega) (by decide +kernel)
    omega
  · intro hAbsent he
    have hW := hFar hAbsent
    have hCap := hNumerical (cap := 4586) (ell := 15858) (by omega) (by decide +kernel)
    omega

/-- For three large nonseeds the two binary-factor counts give bounds at every eleven exponent. -/
theorem core45_seven_large_three_nonseeds_binary_caps_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card = 3 →
      (B.card = 2 ∨ B.card = 3) ∧
      m ≤ (if B.card = 2 then 35310 else 49278) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ (if B.card = 2 then 34746 else 48798)) := by
  intro P T G m e B N hCount hG hN
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  obtain ⟨_, _, hPart, hBLo, hELo, _, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change B.card + E.card + N.card = 7 at hPart
  change 2 ≤ B.card at hBLo
  change 1 ≤ E.card at hELo
  have hCases : B.card = 2 ∨ B.card = 3 := by omega
  obtain ⟨hLow, hLowFar⟩ :=
    core45_seven_large_three_nonseeds_binary_caps_at_low_eleven h hS hm4 he4 hb hCore hCount hG hN
  obtain ⟨hHigh, hHighFar⟩ :=
    core45_seven_large_high_eleven_binary_caps_at_twenty h hS hm4 he4 hb hCore
      hCount hG (show 2 ≤ N.card by omega)
  refine ⟨hCases, ?_, ?_⟩
  · by_cases he : e < 4634
    · have hCap : m ≤ 35310 := hLow he
      rcases hCases with hCard | hCard <;> simp [hCard] <;> omega
    · have hCap : m ≤ sevenLargeHighElevenBinaryCap true N.card B.card := hHigh (by omega)
      rcases hCases with hCard | hCard <;>
        simp [sevenLargeHighElevenBinaryCap, hN, hCard] at hCap ⊢ <;> omega
  · intro hAbsent
    by_cases he : e < 4590
    · have hCap : m ≤ 34746 := hLowFar hAbsent he
      rcases hCases with hCard | hCard <;> simp [hCard] <;> omega
    · have hCap : m ≤ sevenLargeHighElevenBinaryCap false N.card B.card := hHighFar hAbsent (by omega)
      rcases hCases with hCard | hCard <;>
        simp [sevenLargeHighElevenBinaryCap, hN, hCard] at hCap ⊢ <;> omega

#print axioms core45_three_nonseed_weight_le_of_eleven_seed_bound
#print axioms core45_seven_large_three_nonseeds_binary_caps_at_low_eleven
#print axioms core45_seven_large_three_nonseeds_binary_caps_at_twenty

end OMA.Erdos1052Z11SevenLargeThreeNonseedsLowEleven
