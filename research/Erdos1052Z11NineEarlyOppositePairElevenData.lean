import Erdos1052Z11NineOppositePairBudgetCut
import Erdos1052Z11NineTwoElevenOccupiedPairCost
import Erdos1052Z11SophieLargeCompanionWeight
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11NineFarTenthSmallWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineEarlyOppositePairElevenData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineOppositeBinarySophiePairs (core45_nine_two_binary_children_in_opposite_pairs)
open OMA.Erdos1052Z11NineOppositePairCofactorData (core45_nine_opposite_pair_cofactor_data)
open OMA.Erdos1052Z11NineSmallSuccessorWeight (core45_nine_small_successor_weight_le_873)
open OMA.Erdos1052Z11NineFarTenthSmallWeight (core45_far_nine_small_successor_weight_le_767)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineTwoElevenOccupiedPairCost
  (occupied_sophie_pair_cost occupiedSophieNormalizer occupiedSophieRaw)
open OMA.Erdos1052Z11SophieLargeCompanionWeight (sophie_pair_child_weight_le_36)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open private remaining_cofactor_budget from Erdos1052Z11NineOppositePairBudgetCut
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 10000

/-- The opposite occupied Sophie pairs bound the remaining eleven edge, including the
combined binary weight of the small exteriors and the eleven-side child. -/
theorem core45_nine_early_opposite_pair_eleven_data_with_small_weight_relation
    {n b x y z r s t a : ℕ}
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
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → (m = 5314 ∨ m = 5318) → x ∈ B → a ∈ B → a ≠ x →
    E = {y,z} → y ≠ z → N = {r,s,t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) →
    1472 ≤ w r ∧ w r ≤ 4933 ∧ (2345 ≤ (∑ p ∈ S, w p) + w r) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → 1578 ≤ w r) ∧
      j y + j z + j r ≤ e ∧ e ≤ 379078 ∧
      0 < r ∧ 122 * (y * z) = 1 + 11 ^ e ∧
      ∃ A D F : ℕ, 0 < A ∧ 0 < D ∧ 0 < F ∧ A * D * F ≤ 2 ^ 1344 ∧
        y + 1 = 2 * 11 ^ j y * A * r ∧ z + 1 = 2 * 11 ^ j z * D ∧
        r + 1 = 2 ^ w r * 11 ^ j r * F := by
  intro P T S G m e B E N C w j hCount hNine hFourB hmEarly hxB haB hax
    hESet hyz hNSet hrs hrt hst hEdges
  let u := m / 2
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmEven : 2 * u = m := by dsimp only [u]; omega
  have huCases : u = 2657 ∨ u = 2659 := by omega
  have huLo : 2657 ≤ u := by omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by omega)
  obtain ⟨_, _, _, _, sign, q, v, hqx, hva, hxPair, haPair, hxProduct, haProduct⟩ :=
    core45_nine_two_binary_children_in_opposite_pairs h hS hm4 he4 hb hCore hCount hNine
      hFourB (by omega : m < 16986) hxB haB hax hESet hyz hNSet hrs hrt hst hEdges
  change (Q sign).primeFactors = {x,q} at hxPair
  change (Q (!sign)).primeFactors = {a,v} at haPair
  change Q sign = x * q at hxProduct
  change Q (!sign) = a * v at haProduct
  obtain ⟨cf, hPositive, hGrouped, hrPos, hxSucc, hqSucc, hsSucc, haSucc, hvSucc, htSucc,
      hySucc, hzSucc, hrSucc, hRaw, _, _, heHi, _, hAll⟩ :=
    core45_nine_opposite_pair_cofactor_data h hS hm4 he4 hb hCore hCount hNine
      hxB haB hESet hyz hNSet hrs hrt hst hEdges sign hxPair haPair hqx hva
  have hrNot : r ∉ ({s,t} : Finset ℕ) := by simp [hrs, hrt]
  have hNCard : N.card = 3 := by rw [hNSet, Finset.card_insert_of_notMem hrNot, Finset.card_pair hst]
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  rw [hNine, hNCard, hNSet, Finset.sum_insert hrNot, Finset.sum_pair hst] at hSplit
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimes (p : ℕ) (hp : p ∈ G) : p.Prime := (hPrime p (hGP hp)).1
  have hBig (p : ℕ) (hp : p ∈ G) : 10 ^ 45 < p := (Finset.mem_filter.mp hp).2
  have hOdd (p : ℕ) (hp : p ∈ G) : Odd p :=
    (hPrimes p hp).odd_of_ne_two
      (fun heq => (by decide : ¬ (10 : ℕ) ^ 45 < 2) (heq ▸ hBig p hp))
  have hLeftG {p : ℕ} (hp : p ∈ ({x,q,s} : Finset ℕ)) : p ∈ G :=
    hAll (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have hRightG {p : ℕ} (hp : p ∈ ({a,v,t} : Finset ℕ)) : p ∈ G :=
    hAll (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
  have hRestG {p : ℕ} (hp : p ∈ ({y,z,r} : Finset ℕ)) : p ∈ G :=
    hAll (Finset.mem_union_right _ hp)
  have hLeftPos {p : ℕ} (hp : p ∈ ({x,q,s} : Finset ℕ)) : 0 < cf p := hPositive p (hLeftG hp)
  have hRightPos {p : ℕ} (hp : p ∈ ({a,v,t} : Finset ℕ)) : 0 < cf p := hPositive p (hRightG hp)
  have hWeight {p q child : ℕ} (branch : Bool) (hPair : Q branch = p * q)
      (hp : p ∈ G) (hq : q ∈ G) (hc : child ∈ G) (hLink : child ∣ p + 1) :
      w child ≤ (u - 1) / 2 - 36 :=
    sophie_pair_child_weight_le_36 huOdd huLo branch hPair (hBig q hq)
      ((by decide : (3 : ℕ) ≤ 10 ^ 45).trans (hBig p hp).le) (hOdd p hp) (hOdd child hc) hLink
  have hws : w s ≤ (u - 1) / 2 - 36 := hWeight sign hxProduct
    (hLeftG (by simp)) (hLeftG (by simp)) (hLeftG (by simp)) (hxSucc ▸ dvd_mul_left _ _)
  have hwt : w t ≤ (u - 1) / 2 - 36 := hWeight (!sign) haProduct
    (hRightG (by simp)) (hRightG (by simp)) (hRightG (by simp)) (haSucc ▸ dvd_mul_left _ _)
  have hRemainingWeight : 2345 ≤ (∑ p ∈ S, w p) + w r := by omega
  have hwLo : 1472 ≤ w r := by
    have hSmall := core45_nine_small_successor_weight_le_873 h hS hm4 he4 hb hCore hCount hNine
    change (∑ p ∈ S, w p) ≤ 873 at hSmall
    omega
  have hwHi : w r ≤ 4933 := by omega
  have hwFar : (∀ c ∈ closePrimes, ¬ c ∣ n) → 1578 ≤ w r := by
    intro hAbsent
    have hSmall :=
      core45_far_nine_small_successor_weight_le_767 h hS hm4 he4 hb hCore hAbsent hCount hNine
    change (∑ p ∈ S, w p) ≤ 767 at hSmall
    omega
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hmEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hQPos (branch : Bool) : 0 < Q branch := by
    unfold Q
    rcases huCases with hu | hu <;> rw [hu] <;> cases branch <;> decide +kernel
  have hLow {p q : ℕ} (branch : Bool) (hPair : (Q branch).primeFactors = {p,q}) :
      j p ≤ 3 ∨ j q ≤ 3 := by
    have hResidue : (((2 : ℕ) ^ ((u + 1) / 2) % 14641 + (if branch then 1 else 14640)) ^ 2 + 1) % 14641
        ∉ ([2,10,14639,14631] : List ℕ) := by
      rcases huCases with hu | hu <;> rw [hu] <;> cases branch <;> decide +kernel
    obtain ⟨d, hdB, hdDvd, hdLow⟩ := low_eleven_prime_factor_of_sophie_residue huOdd
      (show 2503 ≤ u by omega) hProduct (fun p hp => hPrimes p (hBG hp)) branch hResidue
    have hdF : d ∈ (Q branch).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hPrimes d (hBG hdB), hdDvd, (hQPos branch).ne'⟩
    rw [hPair] at hdF
    rcases Finset.mem_insert.mp hdF with rfl | hdF
    · exact Or.inl hdLow
    · exact Or.inr (Finset.mem_singleton.mp hdF ▸ hdLow)
  have hNorm (branch : Bool) : occupiedSophieNormalizer u branch * Q branch = occupiedSophieRaw u branch := by
    unfold Q
    rcases huCases with hu | hu <;> rw [hu] <;> cases branch <;> decide +kernel
  have hPairCostCases : u = 2657 ∨ u = 2659 ∨ u = 2699 := huCases.imp_right Or.inl
  have hLeft := occupied_sophie_pair_cost sign hPairCostCases (hxProduct ▸ hNorm sign)
    (hLeftPos (by simp)) (hLeftPos (by simp)) (hLeftPos (by simp))
    hxSucc hqSucc hsSucc (show w s ≤ (u - 1) / 2 + 5 by omega) (hLow sign hxPair)
  have hRight := occupied_sophie_pair_cost (!sign) hPairCostCases (haProduct ▸ hNorm (!sign))
    (hRightPos (by simp)) (hRightPos (by simp)) (hRightPos (by simp))
    haSucc hvSucc htSucc (show w t ≤ (u - 1) / 2 + 5 by omega) (hLow (!sign) haPair)
  have hCap : cf y * cf z * cf r ≤ 2 ^ 1344 :=
    remaining_cofactor_budget hGrouped hLeft.le hRight.le (by decide)
  have hyG : y ∈ G := hRestG (by simp)
  have hzG : z ∈ G := hRestG (by simp)
  have hrG : r ∈ G := hRestG (by simp)
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
  have hrNotDvd : ¬ r ∣ 1 + 11 ^ e := (Finset.mem_filter.mp hrN).2.2
  have hyDvd : y ∣ 1 + 11 ^ e := hRaw ▸ (dvd_mul_right y z).mul_left 122
  have hzDvd : z ∣ 1 + 11 ^ e := hRaw ▸ (dvd_mul_left z y).mul_left 122
  have hyr : y ≠ r := fun heq => hrNotDvd (heq ▸ hyDvd)
  have hzr : z ≠ r := fun heq => hrNotDvd (heq ▸ hzDvd)
  have hJSubset : ({y,z,r} : Finset ℕ) ⊆ P := Finset.insert_subset (hGP hyG)
    (Finset.insert_subset (hGP hzG) (Finset.singleton_subset_iff.mpr (hGP hrG)))
  have hBudget11 : e = ∑ p ∈ P, j p := core45_eleven_weight_eq hPrime hBalance hm4 he4
  have hJLe : j y + j z + j r ≤ e := calc
    _ = ∑ p ∈ ({y,z,r} : Finset ℕ), j p := by
      rw [Finset.sum_insert (show y ∉ ({z,r} : Finset ℕ) by simp [hyz, hyr]),
        Finset.sum_pair hzr, Nat.add_assoc]
    _ ≤ ∑ p ∈ P, j p := Finset.sum_le_sum_of_subset_of_nonneg hJSubset (fun p _ _ => Nat.zero_le _)
    _ = e := hBudget11.symm
  exact ⟨hwLo, hwHi, hRemainingWeight, hwFar, hJLe, heHi, hrPos, hRaw, cf y, cf z, cf r,
    hPositive y hyG, hPositive z hzG, hPositive r hrG, hCap, hySucc, hzSucc, hrSucc⟩

#print axioms core45_nine_early_opposite_pair_eleven_data_with_small_weight_relation

/-- The opposite occupied Sophie pairs bound the remaining eleven edge.
The smaller exterior contribution in the far profile raises the child's binary weight floor. -/
theorem core45_nine_early_opposite_pair_eleven_data_with_far_floor {n b x y z r s t a : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → (m = 5314 ∨ m = 5318) → x ∈ B → a ∈ B → a ≠ x →
    E = {y,z} → y ≠ z → N = {r,s,t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) →
    1472 ≤ w r ∧ w r ≤ 4933 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → 1578 ≤ w r) ∧
      j y + j z + j r ≤ e ∧ e ≤ 379078 ∧
      0 < r ∧ 122 * (y * z) = 1 + 11 ^ e ∧
      ∃ A D F : ℕ, 0 < A ∧ 0 < D ∧ 0 < F ∧ A * D * F ≤ 2 ^ 1344 ∧
        y + 1 = 2 * 11 ^ j y * A * r ∧ z + 1 = 2 * 11 ^ j z * D ∧
        r + 1 = 2 ^ w r * 11 ^ j r * F := by
  intro P T G m e B E N C w j hCount hNine hFourB hmEarly hxB haB hax
    hESet hyz hNSet hrs hrt hst hEdges
  obtain ⟨hwLo, hwHi, _, hRest⟩ :=
    core45_nine_early_opposite_pair_eleven_data_with_small_weight_relation h hS hm4 he4 hb hCore
      hCount hNine hFourB hmEarly hxB haB hax hESet hyz hNSet hrs hrt hst hEdges
  exact ⟨hwLo, hwHi, hRest⟩

#print axioms core45_nine_early_opposite_pair_eleven_data_with_far_floor

/-- At binary exponent 5314 or 5318, the opposite occupied Sophie pairs bound
the cofactor product and binary weight on the remaining eleven edge. -/
theorem core45_nine_early_opposite_pair_eleven_data {n b x y z r s t a : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → (m = 5314 ∨ m = 5318) → x ∈ B → a ∈ B → a ≠ x →
    E = {y,z} → y ≠ z → N = {r,s,t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) →
    1472 ≤ w r ∧ w r ≤ 4933 ∧ j y + j z + j r ≤ e ∧ e ≤ 379078 ∧
      0 < r ∧ 122 * (y * z) = 1 + 11 ^ e ∧
      ∃ A D F : ℕ, 0 < A ∧ 0 < D ∧ 0 < F ∧ A * D * F ≤ 2 ^ 1344 ∧
        y + 1 = 2 * 11 ^ j y * A * r ∧ z + 1 = 2 * 11 ^ j z * D ∧
        r + 1 = 2 ^ w r * 11 ^ j r * F := by
  intro P T G m e B E N C w j hCount hNine hFourB hmEarly hxB haB hax
    hESet hyz hNSet hrs hrt hst hEdges
  obtain ⟨hwLo, hwHi, _, hRest⟩ :=
    core45_nine_early_opposite_pair_eleven_data_with_far_floor h hS hm4 he4 hb hCore
      hCount hNine hFourB hmEarly hxB haB hax hESet hyz hNSet hrs hrt hst hEdges
  exact ⟨hwLo, hwHi, hRest⟩

#print axioms core45_nine_early_opposite_pair_eleven_data

end OMA.Erdos1052Z11NineEarlyOppositePairElevenData
