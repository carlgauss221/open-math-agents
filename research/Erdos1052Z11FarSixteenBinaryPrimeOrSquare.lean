import Erdos1052Z11FarSixteenTwoNonseed
import Erdos1052Z11TripleBinarySupplierContradiction

namespace OMA.Erdos1052Z11FarSixteenBinaryPrimeOrSquare

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_5006_and_half_prime_or_ge_12530018 core45_binary_half_prime_ge_2503)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarSixteenHalfIndexCounts (HasCoprimeSplit)
open OMA.Erdos1052Z11FarSixteenTwoNonseed
  (core45_far_small_eleven_three_binary_blocks core45_far_small_eleven_supplier_data)
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)
open OMA.Erdos1052Z11NearSaturatedBlockOutsideFactors
  (all_large_binary_factors_of_block_budget binary_large_factors_of_block_budget)
open OMA.Erdos1052Z11SupplierProductValuation (supplier_product_bound_with_map supplier_image_of_full_card)
open OMA.Erdos1052Z11BinarySupplierProductObstruction
  (binary_exponent_le_of_empty_large_suppliers binary_spare_prime_obstruction)
open OMA.Erdos1052Z11TripleBinarySupplierContradiction (triple_binary_supplier_contradiction)
open OMA.Erdos1052Z11BinarySeedQuotientChain (binary_seed_quotient_chain)
open OMA.Erdos1052Z11CoprimeBinaryHalfFactors (core45_coprime_binary_half_blocks)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private prime_power_of_no_coprime_split from Erdos1052Z11CoprimeBinaryHalfFactors

set_option maxRecDepth 13000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 4200

/-- If the binary half-index is composite and the eleven exponent is short,
three large binary blocks cannot fit in the two far sixteen-exterior profiles. -/
theorem core45_far_small_eleven_two_binary_blocks {n b : ℕ} {A : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (hmLarge : 5315 ≤ padicValNat 2 n)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hALarge : ∀ a ∈ A, 2 ^ 4050 * 10 ^ 264 < a) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → A.length ≤ 2 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let w (r : ℕ) := padicValNat 2 (r + 1)
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let D := A ++ [Y]
  change T.card ≤ 16 → A.length ≤ 2
  change 5315 ≤ m at hmLarge
  intro hCount
  by_contra! hMany
  have hScale : (2 : ℕ) ^ 2615 * 10 ^ 264 ≤ 2 ^ 4050 * 10 ^ 264 := by decide +kernel
  have hCap := core45_far_small_eleven_three_binary_blocks h hS hm4 he4 hb hCore hAbsent heSmall
    hAProd (fun a ha => hScale.trans_lt (hALarge a ha)) hCount
  have hLen : A.length = 3 := by omega
  have hDLen : D.length = 4 := by simp [D, hLen]
  have hScaleU : (10 : ℕ) ^ 264 ≤ 2 ^ 4050 * 10 ^ 264 := by decide +kernel
  obtain ⟨U, N, hUS, hUCard, hUProd, hNT, hNPos, hSPrime, hProdD, hD,
    hW, hNPrime, hSource, hQ⟩ :=
    core45_far_small_eleven_supplier_data h hS hm4 he4 hb hCore hAbsent heSmall
      hAProd (fun a ha => hScaleU.trans_lt (hALarge a ha)) hCount
  let S := T \ N
  let W := ∑ r ∈ N, w r
  change U ⊆ S at hUS
  change (∀ p ∈ S, p.Prime) at hSPrime
  change D.prod ∣ ∏ p ∈ S, p at hProdD
  change (∀ d ∈ D, (∏ p ∈ U, p) < d) at hD
  change m ≤ W + 1258 at hW
  obtain ⟨V, hV, hVCard, _⟩ := separate_list_factors_outside_prefix hUS hSPrime hProdD hD
  have hFour := Finset.card_le_card hV
  rw [hVCard, hDLen] at hFour
  have hTSplit := Finset.card_sdiff_add_card_eq_card hNT
  change S.card + N.card = T.card at hTSplit
  have hSSplit := Finset.card_sdiff_add_card_eq_card hUS
  have hFew : N.card ≤ 3 := by omega
  obtain ⟨f, F, hFMap, hf, hF, hFCard, hLower⟩ :=
    supplier_product_bound_with_map hNPrime hSource
  have hInfo (q : ℕ) (hq : q ∈ F) : q.Prime ∧ (q + 1 ≤ 2 ^ 1351 ∨ q ∣ 2 ^ m + 1) :=
    hQ q (hF hq)
  let B := F.filter (fun q => (2 : ℕ) ^ 1351 < q + 1)
  have hPart : B = F.filter (fun q => (2 : ℕ) ^ 1351 < q + 1) := rfl
  have hBSub : B ⊆ F := Finset.filter_subset _ _
  have hBSplit := Finset.card_sdiff_add_card_eq_card hBSub
  have hBPos : 0 < B.card := by
    by_contra! hEmpty
    have hBEmpty : B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hUpper := binary_exponent_le_of_empty_large_suppliers hPart hBEmpty hW hLower
    omega
  have hBinary (p : ℕ) (hp : p ∈ B) : p.Prime ∧ p ∣ 2 ^ m + 1 := by
    have h := hInfo p (hBSub hp)
    exact ⟨h.1, h.2.resolve_left (Finset.mem_filter.mp hp).2.not_ge⟩
  have hXFull : (2 ^ m + 1) / 5 ∣ 2 ^ m + 1 :=
    Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hSpare {G : Finset ℕ} {L : ℕ}
      (hG : G ⊆ S \ U) (hGInfo : ∀ p ∈ G, p ∣ A.prod ∧ 2 ^ L < p)
      (hOut : ¬ G ⊆ B) (hScale : 1259 + N.card + B.card + 1351 * (F \ B).card ≤ L) : False := by
    obtain ⟨p, hp, hpOut⟩ := Finset.not_subset.mp hOut
    have hpPrime := hSPrime p (Finset.mem_sdiff.mp (hG hp)).1
    have hpDvd := (hAProd ▸ (hGInfo p hp).1).trans hXFull
    have hpLarge := (Nat.pow_le_pow_right Nat.zero_lt_two hScale).trans (hGInfo p hp).2.le
    exact binary_spare_prime_obstruction hPart (by omega : 0 < m) hW hLower
      hInfo hpPrime hpOut hpLarge hpDvd
  by_cases hThree : N.card = 3
  · have hSat : (S \ U).card ≤ (A ++ [Y]).length + 0 := by
      change (S \ U).card ≤ D.length + 0
      omega
    have hBigA (a : ℕ) (ha : a ∈ A) : ((2 : ℕ) ^ 4050) ^ (0 + 1) * (∏ p ∈ U, p) < a := by
      simpa only [Nat.zero_add, pow_one] using
        (Nat.mul_le_mul_left ((2 : ℕ) ^ 4050) hUProd).trans_lt (hALarge a ha)
    obtain ⟨G, hG, hGCard, hGInfo⟩ :=
      all_large_binary_factors_of_block_budget hUS hSPrime hSat hProdD hD hBigA
    by_cases hGB : G ⊆ B
    · have hGBCard := Finset.card_le_card hGB
      have hBC := Finset.card_le_card hBSub
      have hBFull : B.card = 3 := by omega
      have hFThree : F.card = N.card := by omega
      have hBG : B = G := (Finset.eq_of_subset_of_card_le hGB (by omega)).symm
      have hFB : F = B := (Finset.eq_of_subset_of_card_le hBSub (by omega)).symm
      obtain ⟨hInj, hFImage⟩ := supplier_image_of_full_card hFMap hFThree
      obtain ⟨r1, r2, r3, hr12, hr13, hr23, hNTriple⟩ := Finset.card_eq_three.mp hThree
      have hr1 : r1 ∈ N := by simp [hNTriple]
      have hr2 : r2 ∈ N := by simp [hNTriple]
      have hr3 : r3 ∈ N := by simp [hNTriple]
      have hFMem (r : ℕ) (hr : r ∈ N) : f r ∈ F := by
        rw [hFImage]
        exact Finset.mem_image_of_mem f hr
      have hBig (r : ℕ) (hr : r ∈ N) : (2 : ℕ) ^ 4050 ≤ f r := by
        have hfG := hFMem r hr
        rw [hFB, hBG] at hfG
        exact (hGInfo (f r) hfG).2.le
      have hCoeff (r : ℕ) (hr : r ∈ N) : ∃ k : ℕ, 2 ≤ k ∧ f r + 1 = k * r := by
        obtain ⟨hfP, hDiv⟩ := hf r hr
        have hfPrime := (hInfo (f r) (hFMem r hr)).1
        have hfOdd : f r ≠ 2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hfP).1).1
        have hDouble := two_mul_le (hNPrime r hr).1 (hNPrime r hr).2 hfPrime hfOdd hDiv
        obtain ⟨k, hk⟩ := hDiv
        have hkMul : f r + 1 = k * r := by simpa only [Nat.mul_comm] using hk
        rw [hkMul] at hDouble
        exact ⟨k, Nat.le_of_mul_le_mul_right hDouble (hNPrime r hr).1.pos, hkMul⟩
      obtain ⟨k1, hk1, hLane1⟩ := hCoeff r1 hr1
      obtain ⟨k2, hk2, hLane2⟩ := hCoeff r2 hr2
      obtain ⟨k3, hk3, hLane3⟩ := hCoeff r3 hr3
      have hFTriple : F = {f r1, f r2, f r3} := by rw [hFImage, hNTriple]; simp
      have h12 : f r1 ≠ f r2 := fun hEq => hr12 (hInj hr1 hr2 hEq)
      have h13 : f r1 ≠ f r3 := fun hEq => hr13 (hInj hr1 hr3 hEq)
      have h23 : f r2 ≠ f r3 := fun hEq => hr23 (hInj hr2 hr3 hEq)
      have hFProd : (∏ p ∈ F, p) ∣ 2 ^ m + 1 :=
        Finset.prod_primes_dvd _ (fun p hp => (hInfo p hp).1.prime)
          (fun p hp => (hBinary p (hFB ▸ hp)).2)
      obtain ⟨d, hEq⟩ := hFProd
      have hExpand : (∏ p ∈ F, p) = f r1 * (f r2 * f r3) := by
        rw [hFTriple, Finset.prod_insert (by simp [h12, h13]),
          Finset.prod_insert (by simp [h23]), Finset.prod_singleton]
      have hd : 0 < d := by
        by_contra! hd
        simp [Nat.eq_zero_of_le_zero hd] at hEq
      have hSeed : 2 ^ m + 1 = d * f r1 * f r2 * f r3 := by
        rw [hEq, hExpand]
        ac_rfl
      have hWeights : W = w r1 + w r2 + w r3 := by
        rw [show W = ∑ r ∈ N, w r from rfl, hNTriple, Finset.sum_insert (by simp [hr12, hr13]),
          Finset.sum_insert (by simp [hr23]), Finset.sum_singleton, Nat.add_assoc]
      rw [hWeights] at hW
      exact triple_binary_supplier_contradiction (by omega : 5006 ≤ m) hW hd hSeed
        (hBig r1 hr1) (hBig r2 hr2) (hBig r3 hr3)
        (hNPrime r1 hr1).1.two_le (hNPrime r2 hr2).1.two_le (hNPrime r3 hr3).1.two_le
        hk1 hk2 hk3 hLane1 hLane2 hLane3 pow_padicValNat_dvd pow_padicValNat_dvd pow_padicValNat_dvd
    · exact hSpare hG hGInfo hGB (by omega)
  · have hTwo : N.card ≤ 2 := by omega
    by_cases hAll : (F \ B).card = 0
    · have hSlack : (S \ U).card ≤ (A ++ [Y]).length + 2 := by
        change (S \ U).card ≤ D.length + 2
        omega
      have hSmallA (a : ℕ) (ha : a ∈ A) : ((2 : ℕ) ^ 1270) ^ (2 + 1) * (∏ p ∈ U, p) < a := by
        have hScale : (((2 : ℕ) ^ 1270) ^ (2 + 1)) ≤ 2 ^ 4050 := by decide +kernel
        exact ((Nat.mul_le_mul_left _ hUProd).trans
          (Nat.mul_le_mul_right _ hScale)).trans_lt (hALarge a ha)
      obtain ⟨G, hG, hGCard, hGInfo⟩ :=
        all_large_binary_factors_of_block_budget hUS hSPrime hSlack hProdD hD hSmallA
      have hOut : ¬ G ⊆ B := fun hSub => (by omega : ¬ G.card ≤ B.card) (Finset.card_le_card hSub)
      exact hSpare hG hGInfo hOut (by omega)
    · have hN2 : N.card = 2 := by omega
      have hOne : B.card = 1 := by omega
      have hSlack : (S \ U).card ≤ D.length + 1 := by omega
      have hMidA (a : ℕ) (ha : a ∈ A) : 2 ^ 2615 * (∏ p ∈ U, p) < a :=
        ((Nat.mul_le_mul_left _ hUProd).trans hScale).trans_lt (hALarge a ha)
      obtain ⟨G, hG, hGCard, hGInfo⟩ :=
        binary_large_factors_of_block_budget hUS hSPrime hProdD hD hMidA
      change A.length + D.length ≤ G.card + (S \ U).card at hGCard
      have hOut : ¬ G ⊆ B := fun hSub => (by omega : ¬ G.card ≤ B.card) (Finset.card_le_card hSub)
      exact hSpare hG hGInfo hOut (by omega)

/-- At sixteen exteriors in either far profile with the eleven exponent 382
or 386, the binary half-exponent is prime or the square of a prime. -/
theorem core45_far_small_eleven_binary_prime_or_square {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (he : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let s := padicValNat 2 n / 2
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      s.Prime ∨ ∃ p : ℕ, p.Prime ∧ 2503 ≤ p ∧ s = p ^ 2 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let m := padicValNat 2 n
  let s := m / 2
  change (P \ coreWith2179742219647188991 b).card ≤ 16 → s.Prime ∨ _
  intro hCount
  by_cases hsPrime : s.Prime
  · exact Or.inl hsPrime
  have ⟨hmLo, hmCases⟩ := core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore
  have hmLarge : 5315 ≤ m := (by decide : 5315 ≤ 12530018).trans (hmCases.resolve_left hsPrime)
  have hs : 1 < s := by dsimp only [s]; omega
  have hsExp : 2 * s = m := by dsimp only [s, m]; omega
  have hIndex (p : ℕ) (hp : p ∈ s.primeFactorsList) : Odd p ∧ 2503 ≤ p := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hPrime
      (Nat.dvd_of_mem_primeFactorsList hp)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLo⟩
  have hSize : (2 : ℕ) ^ 4050 * 10 ^ 264 < (10 ^ 107) ^ 14 := by decide +kernel
  obtain ⟨A, hLen, hLarge, hSeed⟩ := binary_seed_quotient_chain hIndex
  have hAProd : A.prod = (2 ^ m + 1) / 5 := by
    rw [Nat.prod_primeFactorsList (by omega : s ≠ 0), hsExp] at hSeed
    rw [hSeed, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
  have hFew : s.primeFactorsList.length ≤ 2 := by
    rw [← hLen]
    exact core45_far_small_eleven_two_binary_blocks h hS hm4 he4 hb hCore hAbsent he
      hmLarge hAProd (fun a ha => hSize.trans (hLarge a ha)) hCount
  have hNoSplit : ¬ HasCoprimeSplit s := by
    rintro ⟨a, d, ha, hd, had, hMul⟩
    obtain ⟨B, hBLen, hBLarge, hBProd⟩ :=
      core45_coprime_binary_half_blocks h hS hm4 he4 hb hCore ha hd had hMul
    have hB := core45_far_small_eleven_two_binary_blocks h hS hm4 he4 hb hCore hAbsent he
      hmLarge hBProd (fun p hp => hSize.trans (hBLarge p hp)) hCount
    change B.length = s.primeFactorsList.length + 1 at hBLen
    have hOne : s.primeFactorsList.length ≤ 1 := by omega
    have hsOne : 0 < s.primeFactorsList.length :=
      List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil s).mpr hs)
    have hPair : ∃ p, s.primeFactorsList = [p] := List.length_eq_one_iff.mp (by omega)
    obtain ⟨p, hp⟩ := hPair
    have hEq := Nat.prod_primeFactorsList (by omega : s ≠ 0)
    rw [hp, List.prod_singleton] at hEq
    have hpMem : p ∈ s.primeFactorsList := by rw [hp]; exact List.mem_cons_self
    exact hsPrime (hEq ▸ Nat.prime_of_mem_primeFactorsList hpMem)
  obtain ⟨p, hp, hPower⟩ := prime_power_of_no_coprime_split hs hNoSplit
  have hsPos : 0 < s.primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil s).mpr hs)
  have hTwo : s.primeFactorsList.length = 2 := by
    by_contra hNot
    have hOne : s.primeFactorsList.length = 1 := by omega
    exact hsPrime (by rwa [hPower, hOne, pow_one])
  have hSquare : s = p ^ 2 := by simpa only [hTwo] using hPower
  have hpDvd : p ∣ s := by rw [hSquare]; exact dvd_pow_self p (by decide)
  have hpLow := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hp hpDvd
  exact Or.inr ⟨p, hp, hpLow, hSquare⟩

end OMA.Erdos1052Z11FarSixteenBinaryPrimeOrSquare
