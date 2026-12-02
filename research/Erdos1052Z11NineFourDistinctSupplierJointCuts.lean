import Erdos1052Z11NineFourBinaryChainExcluded
import Erdos1052Z11NineFourOppositePairsData
import Erdos1052Z11NineSuppliedPairHighCompanion
import Erdos1052Z11NineFourElevenPowerOfJointSupport
import Erdos1052Z11NineSuppliedPairActualCorrection
import Erdos1052Z11NineFourDistinctJointValuationCuts
import Erdos1052Z11NineSophieTripleDifference
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourDistinctSupplierJointCuts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11NineFourBinaryChainExcluded (core45_nine_four_nonseed_binary_parents)
open OMA.Erdos1052Z11NineFourOppositePairsData (core45_nine_four_opposite_pairs_data)
open OMA.Erdos1052Z11NineSuppliedPairHighCompanion (core45_nine_supplied_pair_high_companion)
open OMA.Erdos1052Z11NineFourElevenPowerOfJointSupport (core45_nine_four_eleven_power_of_joint_support)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (raw_sophie_block_scale)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineSuppliedPairActualCorrection (supplied_sophie_pair_actual_correction)
open OMA.Erdos1052Z11NineSophieTripleDifference (sophie_triple_corrections_incompatible)
open OMA.Erdos1052Z11NineFourDistinctJointValuationCuts
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_single_eleven_exp_ge_13094)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private square_le_twenty_times_block from Erdos1052Z11NineSophieTripleDifference

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 3000

/-- The joint ordinary cofactor budget of the eleven leaves and the opposite
Sophie pairs controls the eleven power for distinct binary suppliers. -/
theorem core45_nine_four_distinct_supplier_joint_power {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ a, a.Prime ∧ a ≠ 2 ∧ a ^ 2 ∣ n ↔ a = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun a => ¬ a ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun a => 10 ^ 45 < a)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun a => a ∣ X)
    let E := G.filter (fun a => a ∣ Y)
    let N := G.filter (fun a => ¬ a ∣ 2 ^ m + 1 ∧ ¬ a ∣ 1 + 11 ^ e)
    let C (a : ℕ) := G.filter (fun q => q ∣ a + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 4 →
      (∀ a ∈ B, (C a).card ≤ 1) →
      (11 : ℕ) ^ e < (244 * 320 * 10 ^ 508) ^ 2 * 2 ^ (3 * (m / 2) - 771) * 11 ^ 1982 := by
  intro P T G m e X Y B E N C hCount hNine hOne hFourN hSingle
  let w (a : ℕ) := padicValNat 2 (a + 1)
  obtain ⟨hmLo,hFourB,r,s,t,v,p,q,hN,hrs,hrt,hrv,hst,hsv,htv,hrY,hsY,hYG,hpB,hqB,
    _,hWeight,hMap,_⟩ :=
    core45_nine_four_nonseed_binary_parents h hS hm4 he4 hb hCore hCount hNine hOne hFourN
  change N = {r,s,t,v} at hN
  change w t + w v ≤ m - 19643 at hWeight
  change ∀ a ∈ G, C a = ((if a = Y then {r,s} else ∅) ∪
    (if a = p then {t} else ∅)) ∪ (if a = q then {v} else ∅) at hMap
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hrN : r ∈ N := by simp [hN]
  have hsN : s ∈ N := by simp [hN]
  have htN : t ∈ N := by simp [hN]
  have hvN : v ∈ N := by simp [hN]
  have hBNe {a d : ℕ} (ha : a ∈ B) (hd : d ∈ N) : a ≠ d := by
    intro hEq
    have hRaw : a ∣ 2 ^ m + 1 := (Finset.mem_filter.mp ha).2.trans
      (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    exact (Finset.mem_filter.mp hd).2.1 (hEq ▸ hRaw)
  have hNNeY {a : ℕ} (ha : a ∈ N) : a ≠ Y := by
    intro hEq
    have h122 : 122 ∣ 1 + 11 ^ e := by
      rw [Nat.add_comm 1]
      exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
        (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
    exact (Finset.mem_filter.mp ha).2.2 (hEq ▸ Nat.div_dvd_of_dvd h122)
  have hBNeY {a : ℕ} (ha : a ∈ B) : a ≠ Y := by
    intro hEq
    have hX : a ∣ X := (Finset.mem_filter.mp ha).2
    have hY : a ∣ Y := hEq ▸ dvd_refl a
    have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    have hDvd : a ∣ 1 := hCoprime.gcd_eq_one ▸ Nat.dvd_gcd hX hY
    have hLarge : 10 ^ 45 < a := (Finset.mem_filter.mp (hBG ha)).2
    have hEqOne := Nat.dvd_one.mp hDvd
    exact (Nat.not_lt_of_ge (by decide : 1 ≤ (10 : ℕ)^45)) (hEqOne ▸ hLarge)
  have hpq : p ≠ q := by
    intro hEq
    subst q
    have hC : C p = {t,v} := by
      rw [hMap p (hBG hpB)]
      simp [hBNeY hpB]
    have hPCard := hSingle p hpB
    rw [hC, Finset.card_pair htv] at hPCard
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hPCard
  have hpC : C p = {t} := by
    rw [hMap p (hBG hpB)]
    simp [hBNeY hpB, hpq]
  have hqC : C q = {v} := by
    rw [hMap q (hBG hqB)]
    simp [hBNeY hqB, hpq.symm]
  have hEmpty {a : ℕ} (ha : a ∈ N) : C a = ∅ := by
    rw [hMap a (hNG ha)]
    simp [hNNeY ha, (hBNe hpB ha).symm, (hBNe hqB ha).symm]
  have hCY : C Y = {r,s} := by
    rw [hMap Y hYG]
    simp [(hBNeY hpB).symm, (hBNeY hqB).symm]
  have hOther (a : ℕ) (ha : a ∈ B) (hap : a ≠ p) (haq : a ≠ q) : C a = ∅ := by
    rw [hMap a (hBG ha)]
    simp [hBNeY ha, hap, haq]
  obtain ⟨sign,a,d,haB,hdB,hpa,hqd,hPairP,hPairQ,haC,hdC,hProductP,hProductQ⟩ :=
    core45_nine_four_opposite_pairs_data h hS hm4 he4 hb hCore hCount hNine hFourB hmLo
      hpB hqB hpq hpC hqC (hEmpty htN) (hEmpty hvN) hOther
  let u := m / 2
  let Q (s : Bool) := if s then plusBlock u else minusBlock u
  let R (s : Bool) := if s then sophiePlus u else sophieMinus u
  let H := (2 : ℕ) ^ ((u + 1) / 2)
  change m % 4 = 2 at hm4
  have huLo : 9823 ≤ u := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hHPos : 0 < H := Nat.pow_pos (by decide)
  have hwPos {x : ℕ} (hx : x ∈ N) : 1 ≤ w x := by
    have hxP := Finset.mem_of_mem_filter _ (hGP (hNG hx))
    have hxPrime : x.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hxP)
    have hxTwo : x ≠ 2 := (Finset.mem_erase.mp hxP).1
    have hxOdd := hxPrime.odd_of_ne_two hxTwo
    have hxDvd : 2 ^ 1 ∣ x + 1 := by
      rw [pow_one]
      exact Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp hxOdd; omega)
    exact (Nat.pow_dvd_iff_le_padicValNat (p := 2) (k := 1)
      (by decide : 2 ≠ 1) (Nat.succ_ne_zero x)).mp hxDvd
  have htPos := hwPos htN
  have hvPos := hwPos hvN
  have htW : w t ≤ m - 19644 := by omega
  have hvW : w v ≤ m - 19644 := by omega
  let IY : Finset ℕ := {Y,r,s}
  let IP : Finset ℕ := {p,a,t}
  let IQ : Finset ℕ := {q,d,v}
  let I := (IY ∪ IP) ∪ IQ
  have hIY : IY ⊆ G := Finset.insert_subset hYG
    (Finset.insert_subset (hNG hrN) (Finset.singleton_subset_iff.mpr (hNG hsN)))
  have hIP : IP ⊆ G := Finset.insert_subset (hBG hpB)
    (Finset.insert_subset (hBG haB) (Finset.singleton_subset_iff.mpr (hNG htN)))
  have hIQ : IQ ⊆ G := Finset.insert_subset (hBG hqB)
    (Finset.insert_subset (hBG hdB) (Finset.singleton_subset_iff.mpr (hNG hvN)))
  have hI : I ⊆ G := Finset.union_subset (Finset.union_subset hIY hIP) hIQ
  have hYInside : IY ⊆ I :=
    (show IY ⊆ IY ∪ IP from Finset.subset_union_left).trans Finset.subset_union_left
  have hPInside : IP ⊆ I :=
    (show IP ⊆ IY ∪ IP from Finset.subset_union_right).trans Finset.subset_union_left
  have hQInside : IQ ⊆ I := Finset.subset_union_right
  obtain ⟨j,D,hShape,hCap⟩ := core45_nine_joint_successor_support h hS hm4 he4 hb hCore
    hCount hNine hI
  let L (x : ℕ) := ∏ z ∈ D x, z
  let CY := L Y * L r * L s
  let CB (k l z : ℕ) := L k * L l * L z
  have hForm (x : ℕ) (hx : x ∈ I) :
      x + 1 = 2 ^ w x * 11 ^ j x * L x * (∏ y ∈ C x, y) := (hShape x hx).2.2
  have hPos (x : ℕ) (hx : x ∈ I) : 0 < L x := by
    have hF := hForm x hx
    exact Nat.pos_of_ne_zero fun hZero =>
      Nat.succ_ne_zero x (by simpa only [hZero,mul_zero,zero_mul] using hF)
  change r < Y at hrY
  change s < Y at hsY
  have hYNot : Y ∉ ({r,s} : Finset ℕ) := by simp [hrY.ne.symm,hsY.ne.symm]
  have hYProd : (∏ x ∈ IY, L x) = CY := by
    simp only [IY,CY,Finset.prod_insert hYNot,Finset.prod_pair hrs,Nat.mul_assoc]
  have hProdCap {S : Finset ℕ} (hS : S ⊆ I) : (∏ x ∈ S, L x) ≤ 10 ^ 508 := by
    change (∏ x ∈ I, L x) ≤ 10 ^ 508 at hCap
    exact (Finset.prod_le_prod_of_subset_of_one_le' hS (fun x hx _ => hPos x hx)).trans hCap
  have hCYCap : CY ≤ 10 ^ 508 := hYProd ▸ hProdCap hYInside
  have hPairBudget {k l z : ℕ} (hk : k ∈ B) (hl : l ∈ B) (hkl : k ≠ l)
      (hz : z ∈ N) (hzr : z ≠ r) (hzs : z ≠ s) (hIn : ({k,l,z} : Finset ℕ) ⊆ I) :
      CY * CB k l z ≤ 10 ^ 508 := by
    have hOutside (x : ℕ) (hx : x ∈ B) : x ∉ IY := by
      simp [IY,hBNeY hx,hBNe hx hrN,hBNe hx hsN]
    have hZNot : z ∉ IY := by simp [IY,hNNeY hz,hzr,hzs]
    have hDisj : Disjoint IY ({k,l,z} : Finset ℕ) := by
      apply Finset.disjoint_left.mpr
      intro x hx hxPair
      rcases (show x = k ∨ x = l ∨ x = z from by
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hxPair) with hEq | hEq | hEq
      · exact hOutside k hk (hEq ▸ hx)
      · exact hOutside l hl (hEq ▸ hx)
      · exact hZNot (hEq ▸ hx)
    have hKNot : k ∉ ({l,z} : Finset ℕ) := by simp [hkl,hBNe hk hz]
    have hPairProd : (∏ x ∈ ({k,l,z} : Finset ℕ), L x) = CB k l z := by
      simp only [CB,Finset.prod_insert hKNot,Finset.prod_pair (hBNe hl hz),Nat.mul_assoc]
    have hJoint := hProdCap (Finset.union_subset hYInside hIn)
    rw [Finset.prod_union hDisj,hYProd,hPairProd] at hJoint
    exact hJoint
  have hPCap : CY * CB p a t ≤ 10 ^ 508 := hPairBudget hpB haB hpa htN hrt.symm hst.symm hPInside
  have hQCap : CY * CB q d v ≤ 10 ^ 508 := hPairBudget hqB hdB hqd hvN hrv.symm hsv.symm hQInside
  have hBinaryWeight {x : ℕ} (hx : x ∈ B) : w x = 1 := by
    have hxP := Finset.mem_of_mem_filter _ (hGP (hBG hx))
    have hxPrime : x.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hxP)
    have hxTwo : x ≠ 2 := (Finset.mem_erase.mp hxP).1
    have hxRaw : x ∣ 2 ^ m + 1 := (Finset.mem_filter.mp hx).2.trans
      (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    exact binary_weight_of_even_seed hxPrime hxTwo (by omega : m % 2 = 0) hxRaw
  have hElevenWeight (x : ℕ) (hx : x ∈ I) : j x ≤ padicValNat 11 (x + 1) := by
    have hxDiv : (11 : ℕ) ^ j x ∣ x + 1 := ⟨2 ^ w x * L x * (∏ y ∈ C x, y), by
      rw [hForm x hx]
      ac_rfl⟩
    exact (Nat.pow_dvd_iff_le_padicValNat (p := 11) (k := j x)
      (by decide : 11 ≠ 1) (Nat.succ_ne_zero x)).mp hxDiv
  have hCorrection {k l z : ℕ} (s : Bool) (hk : k ∈ B) (hl : l ∈ B) (hkl : k ≠ l) (hz : z ∈ N)
      (hPair : (Q s).primeFactors = {k,l}) (hProd : Q s = k*l) (hkC : C k = {z})
      (hlC : C l = ∅) (hzC : C z = ∅) (hzW : w z ≤ m - 19644) (hIn : ({k,l,z} : Finset ℕ) ⊆ I)
      (hShort : 320 * (2 ^ w z * 11 ^ 501 * CB k l z) < H) :
      ∃ P K : ℕ, 4 * H < (11 : ℕ) ^ K ∧ P < H ∧ (11 : ℕ) ^ K ∣ R s + P := by
    obtain ⟨hkLo, _, hzLo⟩ := core45_nine_supplied_pair_high_companion h hS hm4 he4 hb hCore
      s hCount hNine hmLo hk hl hkl hz hPair hkC hlC hzC hzW
    have hkI : k ∈ I := hIn (by simp)
    have hlI : l ∈ I := hIn (by simp)
    have hzI : z ∈ I := hIn (by simp)
    have hkForm := hForm k hkI
    have hlForm := hForm l hlI
    have hzForm := hForm z hzI
    rw [hBinaryWeight hk,pow_one,hkC,Finset.prod_singleton] at hkForm
    rw [hBinaryWeight hl,pow_one,hlC,Finset.prod_empty,mul_one] at hlForm
    rw [hzC,Finset.prod_empty,mul_one] at hzForm
    obtain ⟨c,hc,hScale⟩ := raw_sophie_block_scale huOdd s
    have hSquare := square_le_twenty_times_block huLo huOdd s hc hScale
    change H ^ 2 ≤ 20 * Q s at hSquare
    rw [hProd] at hSquare
    change R s = c * Q s at hScale
    rw [hProd, ← Nat.mul_assoc] at hScale
    have hSum : j k + j z ≤ 501 := Nat.add_le_add
      ((hElevenWeight k hkI).trans hkLo) ((hElevenWeight z hzI).trans hzLo)
    obtain ⟨hPower,hSmall,hDiv⟩ := supplied_sophie_pair_actual_correction hSquare hc hScale hHPos
      (hPos _ hkI) (hPos _ hlI) (hPos _ hzI) hSum hkForm hlForm hzForm hShort
    exact ⟨c*k,j l,hPower,hSmall,hDiv⟩
  have hLarge : H ≤ 320 * (2 ^ w t * 11 ^ 501 * CB p a t) ∨
      H ≤ 320 * (2 ^ w v * 11 ^ 501 * CB q d v) := by
    by_contra! hSmall
    obtain ⟨P,K,hK,hP,hDivP⟩ := hCorrection sign hpB haB hpa htN hPairP hProductP hpC haC
      (hEmpty htN) htW hPInside hSmall.1
    obtain ⟨S,L,hL,hS,hDivS⟩ := hCorrection (!sign) hqB hdB hqd hvN hPairQ hProductQ hqC hdC
      (hEmpty hvN) hvW hQInside hSmall.2
    cases sign
    · exact sophie_triple_corrections_incompatible huLo hL hK hS hP hDivS hDivP
    · exact sophie_triple_corrections_incompatible huLo hK hL hP hS hDivP hDivS
  have hPower := core45_nine_four_eleven_power_of_joint_support (I := I) (j := j) (D := D)
    h hS hm4 he4 hb hCore hCount hNine hOne hYG hrs hYInside hCY (hEmpty hrN) (hEmpty hsN)
    hShape hCYCap
  change (11 : ℕ) ^ e < (244 * CY) ^ 2 * 2 ^ (2 * (w r + w s)) * 11 ^ 980 at hPower
  let U := T.filter (fun a => a ≤ 10 ^ 45)
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ a ∈ U, w a) + (G.card - N.card) + (∑ a ∈ N, w a) + 379 at hSplit
  have hrNot : r ∉ ({s,t,v} : Finset ℕ) := by simp [hrs,hrt,hrv]
  have hsNot : s ∉ ({t,v} : Finset ℕ) := by simp [hst,hsv]
  rw [hNine, hFourN, hN, Finset.sum_insert hrNot, Finset.sum_insert hsNot, Finset.sum_pair htv]
    at hSplit
  have hmEq : m = 2 * u := by dsimp only [u]; omega
  have hBudgetT : w r + w s + w t ≤ m - 385 := by omega
  have hBudgetV : w r + w s + w v ≤ m - 385 := by omega
  have hePower : (11 : ℕ) ^ e < (244 * 320 * 10 ^ 508) ^ 2 * 2 ^ (3 * u - 771) * 11 ^ 1982 := by
    rcases hLarge with hT | hV
    · exact nine_four_distinct_joint_eleven_power_lt hmEq huOdd huLo hBudgetT hPCap rfl hHPos hT hPower
    · exact nine_four_distinct_joint_eleven_power_lt hmEq huOdd huLo hBudgetV hQCap rfl hHPos hV hPower
  exact hePower

/-- The joint power inequality gives the common and far valuation bounds. -/
theorem core45_nine_four_distinct_supplier_joint_cuts {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ a, a.Prime ∧ a ≠ 2 ∧ a ^ 2 ∣ n ↔ a = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun a => ¬ a ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun a => 10 ^ 45 < a)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun a => a ∣ X)
    let E := G.filter (fun a => a ∣ Y)
    let N := G.filter (fun a => ¬ a ∣ 2 ^ m + 1 ∧ ¬ a ∣ 1 + 11 ^ e)
    let C (a : ℕ) := G.filter (fun q => q ∣ a + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 4 →
      (∀ a ∈ B, (C a).card ≤ 1) →
      23870 ≤ m ∧ e ≤ 95390 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → e ≤ 91578) := by
  intro P T G m e X Y B E N C hCount hNine hOne hFourN hSingle
  let u := m / 2
  change m % 4 = 2 at hm4
  have hmEq : m = 2 * u := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have heLo : 13094 ≤ e :=
    core45_nine_single_eleven_exp_ge_13094 h hS hm4 he4 hb hCore hCount hNine hOne
  have hePower := core45_nine_four_distinct_supplier_joint_power h hS hm4 he4 hb hCore
    hCount hNine hOne hFourN hSingle
  obtain ⟨hmFloor,heCommon,heFar⟩ := nine_four_distinct_joint_valuation_cuts hmEq huOdd he4 heLo hePower
  have hmCaps := core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change m ≤ (if G.card = 9 then 213670 else 394346) ∧
    ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ (if G.card = 9 then 204882 else 376626)) at hmCaps
  rw [if_pos hNine, if_pos hNine] at hmCaps
  exact ⟨hmFloor,heCommon hmCaps.1,fun hFar => heFar (hmCaps.2 hFar)⟩

#print axioms core45_nine_four_distinct_supplier_joint_power
#print axioms core45_nine_four_distinct_supplier_joint_cuts

end OMA.Erdos1052Z11NineFourDistinctSupplierJointCuts
