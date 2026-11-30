import Erdos1052Z11ElevenSquareExteriorTail
import Erdos1052Z11NearFourteenTenSmallExteriors
import Erdos1052Z11NearFourteenNinthCut
import Erdos1052Z11LargeTailAbundanceGap
import Erdos1052Z11CriticalNinthGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourteenElevenSquareNinth

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg abundance_eq_of_balance)
open OMA.Erdos1052Z11ElevenSquareExteriorTail (core45_eleven_square_tail)
open OMA.Erdos1052Z11NearFourteenTenSmallExteriors (near_prefix_in_original_exterior)
open OMA.Erdos1052Z11NearFourteenNinthCut (NearFourteenEightCatalogs near_fourteen_ninth_cut_with_catalogs)
open OMA.Erdos1052Z11NearTenPrefixBudget (near_ten_prefix_budget)
open OMA.Erdos1052Z11NearFourteenTailCap (near_fourteen_tail_cap)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearFourBounds (threshold_lt_of_balance)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11LargeTailAbundanceGap (large_tail_abundance_factor_le)
open OMA.Erdos1052Z11CriticalNinthGap (critical_ninth_eq_succ_of_lower_threshold abundance_gap_le_of_factor_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private prefix_weight_lt_two from Erdos1052Z11NearFourBounds
open private W weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 17000
set_option maxHeartbeats 5100000
set_option exponentiation.threshold 5100

private theorem exterior_prefix_complement (P C S : Finset ℕ) (c z : ℕ) :
    P \ insert z (insert c C ∪ S) = (P \ C) \ insert c (S ∪ {z}) := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

private theorem ninth_prefix_gap {A B z : ℕ} {F : ℚ}
    (hFLo : 1 ≤ F) (hFHi : F ≤ 1 + 63 / 10 ^ 130)
    (hEq : F * (((A : ℚ) / B) * W z) = 2) :
    2 - (((A : ℚ) / B) * W z) ≤ 126 / 10 ^ 130 := by
  have hRnonneg : 0 ≤ ((A : ℚ) / B) * W z :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg A) (Nat.cast_nonneg B)) (zero_le_one.trans (weight_one z))
  calc
    _ ≤ 2 * (63 / (10 : ℚ) ^ 130) :=
      abundance_gap_le_of_factor_le hRnonneg (by positivity) hFLo hFHi hEq
    _ = _ := by ring

/-- The catalog and product facts at the exact critical ninth. -/
structure NearSquareNinthData (b c p q r s t u v w z : ℕ) : Prop where
  catalogs : NearFourteenEightCatalogs b c p q r s t u v w
  positiveDenominator : 0 < (nearPrefixProducts b c [p,q,r,s,t,u,v,w]).2
  prefixBelowTwo : (nearPrefixProducts b c [p,q,r,s,t,u,v,w]).1 <
    2 * (nearPrefixProducts b c [p,q,r,s,t,u,v,w]).2
  oddEighth : Odd w
  oddNinth : Odd z
  eighthLtNinth : w < z

/-- With a square eleven half-exponent, the ninth exterior after the close
prime is exactly the first integer above the eight-prime threshold. -/
theorem near_fourteen_eleven_square_ninth_catalogs {n b c k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hk : k.Prime) (hkLo : 191 ≤ k) (hSquare : n.factorization 11 / 2 = k ^ 2)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 14) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := insert c (coreWith2179742219647188991 b)
    ∃ p q r s t u v w z : ℕ,
      let xs := ([p,q,r,s,t,u,v,w] : List ℕ)
      let D := C ∪ xs.toFinset
      (∀ a ∈ [p,q,r,s,t,u,v,w,z], a ∈ P \ C) ∧
      ([p,q,r,s,t,u,v,w,z] : List ℕ).Pairwise (· < ·) ∧
      z ∈ P \ D ∧ (∀ a ∈ P \ D, z ≤ a) ∧
      z = lowerThreshold (nearPrefixProducts b c xs) + 1 ∧
      lowerThreshold (nearPrefixProducts b c xs) ≤ 10 ^ 37 ∧
      2 - (((nearPrefixProducts b c xs).1 : ℚ) / (nearPrefixProducts b c xs).2) * W z ≤
        126 / 10 ^ 130 ∧
      p < 1167 * 10 ^ 18 ∧ q < 2221 * 10 ^ 19 ∧ r < 1063 * 10 ^ 20 ∧
      s < 1001 * 10 ^ 22 ∧ t < 1891 * 10 ^ 23 ∧ u < 481 * 10 ^ 26 ∧
      v < 851 * 10 ^ 27 ∧ w < 201 * 10 ^ 29 ∧ z < 3 * 10 ^ 37 + 7 ∧
      NearSquareNinthData b c p q r s t u v w z := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let C' := insert c C
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let L : ℕ := 10 ^ 130
  have hkSquareLo : 191 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hkLo 2
  change e / 2 = k ^ 2 at hSquare
  have he382 : 382 ≤ e := by omega
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hAbundance : seedRatio m e * ∏ a ∈ P, W a = 2 := abundance_eq_of_balance hP E
  have hC'P : C' ⊆ P := (near_fourteen_tail_cap h hS hm4 he4 hb hCore hc hcD he382 hCount).1
  obtain ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,hzOut,hzMin,hT8,hpHi,hqHi,hrHi,hsHi,htHi,huHi,hvHi,hwHi,hzHi,hCatalog⟩ :=
    near_fourteen_ninth_cut_with_catalogs h hS hm4 he4 hb hCore hc hcD he382 hCount
  let xs : List ℕ := [p,q,r,s,t,u,v,w]
  let D := C' ∪ xs.toFinset
  let D' := insert z D
  let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
  let R := nearPrefixProducts b c xs
  obtain ⟨hDistinct, hU⟩ := near_prefix_in_original_exterior (P := P) (xs := [p,q,r,s,t,u,v,w,z]) hb hc
    (hC'P (Finset.mem_insert_self c C)) (hOrder.imp ne_of_lt) hOuter
  have hBudget : U.card = 10 ∧ (∀ a ∈ U, a < 10 ^ 39) ∧
      (∑ a ∈ U, padicValNat 2 (a + 1)) ≤ 840 ∧ (∏ a ∈ U, a) ≤ 10 ^ 265 :=
    near_ten_prefix_budget hDistinct hc hpHi hqHi hrHi hsHi htHi huHi hvHi hwHi hzHi
  obtain ⟨hUCard,hSmall,hVal,hProd⟩ := hBudget
  have hBlock : 122 * (10 ^ 265 * L) < 11 ^ (2 * k) :=
    (by decide +kernel : 122 * ((10 : ℕ) ^ 265 * L) < 11 ^ 382).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hkLo))
  obtain ⟨hRest, hLarge⟩ :=
    core45_eleven_square_tail (U := U) (L := L) h hS hm4 he4 hb hCore he382 hk hkLo hSquare
      (by decide +kernel : 0 < L) (by decide +kernel : L ≤ 10 ^ 700) hBlock
      hCount hU hUCard hSmall hVal hProd
  have hUForm : U = insert c (xs.toFinset ∪ {z}) := by
    change (c :: (xs ++ [z])).toFinset = _
    have hOne : ([z] : List ℕ).toFinset = {z} := by simp
    rw [List.toFinset_cons, List.toFinset_append, hOne]
  have hRestP : P \ D' = T \ U := by
    rw [hUForm]
    exact exterior_prefix_complement P C xs.toFinset c z
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmPow : L ≤ 2 ^ m := (by decide +kernel : L ≤ 2 ^ 5006).trans
    (Nat.pow_le_pow_right Nat.zero_lt_two hmLo)
  have hePow : L ≤ 11 ^ e := (by decide +kernel : L ≤ 11 ^ 382).trans
    (Nat.pow_le_pow_right (by decide) he382)
  let F := seedRatio m e * ∏ a ∈ P \ D', W a
  have hSmallCard : (P \ D').card ≤ 4 := by rw [hRestP, hRest]
  have hLargeP (a : ℕ) (ha : a ∈ P \ D') : L ≤ a := by
    rw [hRestP] at ha
    exact (hLarge a ha).le
  have hFHi : F ≤ 1 + 63 / (10 : ℚ) ^ 130 := by
    have hCap : F ≤ 1 + 63 / (L : ℚ) :=
      large_tail_abundance_factor_le (by decide +kernel) hSmallCard hLargeP hmPow hePow
    simpa only [L, Nat.cast_pow, Nat.cast_ofNat] using hCap
  have hFLo : 1 ≤ F := by
    have hmOne : (1 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ m := le_add_of_nonneg_right (by positivity)
    have heOne : (1 : ℚ) ≤ 1 + 1 / (11 : ℚ) ^ e := le_add_of_nonneg_right (by positivity)
    have hSeedOne : (1 : ℚ) ≤ seedRatio m e := by
      unfold seedRatio
      simpa only [one_mul] using mul_le_mul hmOne heOne (by positivity) (by positivity)
    simpa only [one_mul] using mul_le_mul hSeedOne
      (Finset.one_le_prod fun a _ => weight_one a) (by positivity) (seedRatio_nonneg m e)
  have hOuter8 (a : ℕ) (ha : a ∈ xs) : a ∈ P \ C' := hOuter a (List.mem_append_left [z] ha)
  have hNodup9 : (xs ++ [z]).Nodup := hOrder.imp ne_of_lt
  have hNodup8 : xs.Nodup := (List.nodup_append'.mp hNodup9).1
  have hDP : D ⊆ P := Finset.union_subset hC'P fun a ha => (Finset.mem_sdiff.mp
    (hOuter8 a (List.mem_toFinset.mp ha))).1
  have hzP : z ∈ P := (Finset.mem_sdiff.mp hzOut).1
  have hzD : z ∉ D := (Finset.mem_sdiff.mp hzOut).2
  obtain ⟨hDen, hR⟩ := near_prefix_products_data hP hb hc hC'P hNodup8 hOuter8
  change 0 < R.2 at hDen
  change (∏ a ∈ D, W a) = (R.1 : ℚ) / R.2 at hR
  have hRaw := prefix_weight_lt_two hDP hAbundance
  rw [hR, div_lt_iff₀ (show (0 : ℚ) < R.2 by exact_mod_cast hDen)] at hRaw
  have hGap : R.1 < 2 * R.2 := by exact_mod_cast hRaw
  have hAbove : lowerThreshold R < z := threshold_lt_of_balance hDP hzOut
    (hP z hzP).1.pos hDen hR hAbundance
  have hDP' : D' ⊆ P := Finset.insert_subset hzP hDP
  have hEq : F * (((R.1 : ℚ) / R.2) * W z) = 2 := by
    rw [mul_comm ((R.1 : ℚ) / R.2), ← hR, ← Finset.prod_insert hzD]
    change (seedRatio m e * ∏ a ∈ P \ D', W a) * (∏ a ∈ D', W a) = 2
    rw [mul_assoc, Finset.prod_sdiff hDP', hAbundance]
  have hZ : z = lowerThreshold R + 1 :=
    critical_ninth_eq_succ_of_lower_threshold hDen hGap hzHi.le hAbove hFLo hFHi hEq
  have hRawGap : 2 - (((R.1 : ℚ) / R.2) * W z) ≤ 126 / 10 ^ 130 :=
    ninth_prefix_gap (A := R.1) (B := R.2) hFLo hFHi hEq
  have hwP : w ∈ P := (Finset.mem_sdiff.mp (hOuter w (by simp))).1
  have hwOdd : Odd w := (hP w hwP).1.odd_of_ne_two (hP w hwP).2
  have hzOdd : Odd z := (hP z hzP).1.odd_of_ne_two (hP z hzP).2
  have hOrderTail : ([w,z] : List ℕ).Pairwise (· < ·) :=
    hOrder.sublist (List.sublist_append_right [p,q,r,s,t,u,v] [w,z])
  have hwz : w < z := by simpa using hOrderTail
  have hData : NearSquareNinthData b c p q r s t u v w z :=
    ⟨hCatalog,hDen,hGap,hwOdd,hzOdd,hwz⟩
  exact ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,hzOut,hzMin,hZ,hT8,hRawGap,
    hpHi,hqHi,hrHi,hsHi,htHi,huHi,hvHi,hwHi,hzHi,hData⟩

/-- The exact critical ninth with its abundance and size bounds. -/
theorem near_fourteen_eleven_square_exact_ninth {n b c k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hk : k.Prime) (hkLo : 191 ≤ k) (hSquare : n.factorization 11 / 2 = k ^ 2)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 14) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := insert c (coreWith2179742219647188991 b)
    ∃ p q r s t u v w z : ℕ,
      let xs := ([p,q,r,s,t,u,v,w] : List ℕ)
      let D := C ∪ xs.toFinset
      (∀ a ∈ [p,q,r,s,t,u,v,w,z], a ∈ P \ C) ∧
      ([p,q,r,s,t,u,v,w,z] : List ℕ).Pairwise (· < ·) ∧
      z ∈ P \ D ∧ (∀ a ∈ P \ D, z ≤ a) ∧
      z = lowerThreshold (nearPrefixProducts b c xs) + 1 ∧
      lowerThreshold (nearPrefixProducts b c xs) ≤ 10 ^ 37 ∧
      2 - (((nearPrefixProducts b c xs).1 : ℚ) / (nearPrefixProducts b c xs).2) * W z ≤
        126 / 10 ^ 130 ∧
      p < 1167 * 10 ^ 18 ∧ q < 2221 * 10 ^ 19 ∧ r < 1063 * 10 ^ 20 ∧
      s < 1001 * 10 ^ 22 ∧ t < 1891 * 10 ^ 23 ∧ u < 481 * 10 ^ 26 ∧
      v < 851 * 10 ^ 27 ∧ w < 201 * 10 ^ 29 ∧ z < 3 * 10 ^ 37 + 7 := by
  obtain ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,hz,hzMin,hZ,hT8,hGap,
      hp,hq,hr,hs,ht,hu,hv,hw,hzHi,_⟩ :=
    near_fourteen_eleven_square_ninth_catalogs h hS hm4 he4 hb hCore hc hcD hk hkLo hSquare hCount
  exact ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,hz,hzMin,hZ,hT8,hGap,hp,hq,hr,hs,ht,hu,hv,hw,hzHi⟩

end OMA.Erdos1052Z11NearFourteenElevenSquareNinth
