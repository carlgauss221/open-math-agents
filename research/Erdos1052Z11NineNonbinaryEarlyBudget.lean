import Erdos1052Z11NineBinaryExponentCases
import Erdos1052Z11NineEarlyOccupiedSophiePair
import Erdos1052Z11NineOccupiedSophieCost3761
import Erdos1052Z11NineJointCofactorData
import Erdos1052Z11NineThreeElevenEarlyCleanPairCost

namespace OMA.Erdos1052Z11NineNonbinaryEarlyBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineBinaryExponentCases (core45_nine_binary_exponent_cases_at_twenty)
open OMA.Erdos1052Z11NineTerminalBinaryTopology (core45_nine_single_binary_child_of_eleven_third)
open OMA.Erdos1052Z11NineJointCofactorData (core45_nine_joint_cofactor_data)
open OMA.Erdos1052Z11NineEarlyOccupiedSophiePair (core45_nine_early_occupied_sophie_pair)
open OMA.Erdos1052Z11NineOccupiedSophieCost3761 (nine_occupied_sophie_pair_cost_3761)
open OMA.Erdos1052Z11NineThreeElevenEarlyCleanPairCost
  (core45_nine_three_eleven_early_clean_pair_budget)
open OMA.Erdos1052Z11NineTwoElevenOccupiedPairCost
  (occupied_sophie_pair_cost occupiedSophieNormalizer occupiedSophieRaw)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 21000000
set_option exponentiation.threshold 10000

/-- When the third edge starts on the eleven side, the occupied binary
block excludes 7522 and bounds the ordinary cofactors on the eleven side. -/
theorem core45_nine_eleven_side_small_cofactors {n b x y z r s t a : ℕ}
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
    T.card ≤ 20 → G.card = 9 → B.card = 4 → x ∈ B → E = {y,z} → y ≠ z →
    N = {r,s,t} → r ≠ s → r ≠ t → s ≠ t → (a ∈ E ∨ a = r) →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) →
    (m = 5314 ∨ m = 5318) ∧ ∃ cf : ℕ → ℕ,
      (∀ p ∈ G, 0 < cf p) ∧
      (∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q) ∧
      w s ≤ (m / 2 - 1) / 2 + 5 ∧ cf y * cf z * cf r * cf t ≤ 2 ^ 203 := by
  intro P T G m e B E N C w j hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst
    hKind hEdges
  let u := m / 2
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  let F (sign : Bool) := (Q sign).primeFactors
  change m % 4 = 2 at hm4
  have hmAll : m = 5314 ∨ m = 5318 ∨ m = 7522 :=
    core45_nine_binary_exponent_cases_at_twenty h hS hm4 he4 hb hCore hCount hNine
  have hmShort : m < 8314 := by omega
  have hm : m = 2 * u := by dsimp only [u]; omega
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (hGP hp)))
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  have hzE : z ∈ E := hESet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
  have hsN : s ∈ N := hNSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have htN : t ∈ N := hNSet.symm ▸
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition hPrime hBig hm4 he4
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have neBE {p q : ℕ} (hp : p ∈ B) (hq : q ∈ E) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hBE hp (heq ▸ hq)
  have neBN {p q : ℕ} (hp : p ∈ B) (hq : q ∈ N) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hBN hp (heq ▸ hq)
  have neEN {p q : ℕ} (hp : p ∈ E) (hq : q ∈ N) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hEN hp (heq ▸ hq)
  obtain ⟨hCx, hCs, hOther⟩ := core45_nine_single_binary_child_of_eleven_third
    h hS hm4 he4 hb hCore hxB hESet hNSet hrs hKind hEdges
  change C x = {s} at hCx
  change C s = ∅ at hCs
  change ∀ p ∈ B, p ≠ x → C p = ∅ at hOther
  have hsDvd : s ∣ x + 1 :=
    (Finset.mem_filter.mp (show s ∈ C x by rw [hCx]; simp)).2
  obtain ⟨huLo, huHi, _, huMem, sign, q, hqB, hqx, hPair, hQ, hOtherB, hOtherCard,
      hDisj, hsWeight, hLow⟩ := core45_nine_early_occupied_sophie_pair
    h hS hm4 he4 hb hCore hCount hNine hFourB hmShort hxB (hNG hsN) hsDvd
  change F sign = {x,q} at hPair
  change Q sign = x * q at hQ
  change F (!sign) ⊆ B at hOtherB
  change (F (!sign)).card = 2 at hOtherCard
  change Disjoint (F sign) (F (!sign)) at hDisj
  change w s ≤ (u - 1) / 2 + 5 at hsWeight
  obtain ⟨cf, hPositive, hJoint, hShape⟩ :=
    core45_nine_joint_cofactor_data h hS hm4 he4 hb hCore hCount hNine
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  have hBinaryWeight (p : ℕ) (hpB : p ∈ B) : w p = 1 := by
    have hDvd := (Finset.mem_filter.mp hpB).2.trans
      (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    exact binary_weight_of_even_seed (hPrime p (hBG hpB))
      (fun heq => (by decide : ¬ 122 < 2) (heq ▸ hBig p (hBG hpB))) (by omega) hDvd
  have hxShape : x + 1 = 2 * 11 ^ j x * cf x * s := by
    simpa only [hBinaryWeight x hxB, pow_one, hCx, Finset.prod_singleton] using hShape x (hBG hxB)
  have hqShape : q + 1 = 2 * 11 ^ j q * cf q := by
    simpa only [hBinaryWeight q hqB, pow_one, hOther q hqB hqx, Finset.prod_empty, mul_one]
      using hShape q (hBG hqB)
  have hsShape : s + 1 = 2 ^ w s * 11 ^ j s * cf s := by
    simpa only [hCs, Finset.prod_empty, mul_one] using hShape s (hNG hsN)
  let W := F (!sign)
  have hxW : x ∉ W := Finset.disjoint_left.mp hDisj (by rw [hPair]; simp)
  have hqW : q ∉ W := Finset.disjoint_left.mp hDisj (by rw [hPair]; simp)
  have hClean (p : ℕ) (hpW : p ∈ W) : p + 1 = 2 * 11 ^ j p * cf p := by
    have hpB := hOtherB hpW
    have hpx : p ≠ x := fun heq => hxW (heq ▸ hpW)
    simpa only [hBinaryWeight p hpB, pow_one, hOther p hpB hpx, Finset.prod_empty, mul_one]
      using hShape p (hBG hpB)
  have hOutside : (∏ p ∈ G \ W, cf p) ≤ 2 ^ (if u ≤ 2699 then 375 else 253) :=
    core45_nine_three_eleven_early_clean_pair_budget (cf := cf)
      h hS hm4 he4 hb hCore (!sign) hCount hNine huLo (huHi.trans (by decide)) huMem
      hPositive hJoint hClean hOtherCard
  let I : Finset ℕ := {x,q,s}
  let J : Finset ℕ := {y,z,r,t}
  have hOutsideN {p : ℕ} (hp : p ∈ N) : p ∈ G \ W :=
    Finset.mem_sdiff.mpr ⟨hNG hp, fun hpW => Finset.disjoint_left.mp hBN (hOtherB hpW) hp⟩
  have hOutsideE {p : ℕ} (hp : p ∈ E) : p ∈ G \ W :=
    Finset.mem_sdiff.mpr ⟨hEG hp, fun hpW => Finset.disjoint_left.mp hBE (hOtherB hpW) hp⟩
  have hI : I ⊆ G \ W := Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hBG hxB, hxW⟩)
    (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hBG hqB, hqW⟩)
      (Finset.singleton_subset_iff.mpr (hOutsideN hsN)))
  have hJ : J ⊆ G \ W := Finset.insert_subset (hOutsideE hyE)
    (Finset.insert_subset (hOutsideE hzE) (Finset.insert_subset (hOutsideN hrN)
      (Finset.singleton_subset_iff.mpr (hOutsideN htN))))
  have hIJDisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro p hpI hpJ
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
    rcases hpI with rfl | rfl | rfl
    · simp [J, neBE hxB hyE, neBE hxB hzE, neBN hxB hrN, neBN hxB htN] at hpJ
    · simp [J, neBE hqB hyE, neBE hqB hzE, neBN hqB hrN, neBN hqB htN] at hpJ
    · simp [J, (neEN hyE hsN).symm, (neEN hzE hsN).symm, hrs.symm, hst] at hpJ
  have hProdI : (∏ p ∈ I, cf p) = cf x * cf q * cf s := by
    rw [show I = insert x ({q,s} : Finset ℕ) from rfl,
      Finset.prod_insert (show x ∉ ({q,s} : Finset ℕ) by simp [hqx.symm, neBN hxB hsN]),
      Finset.prod_pair (neBN hqB hsN), mul_assoc]
  have hProdJ : (∏ p ∈ J, cf p) = cf y * cf z * cf r * cf t := by
    rw [show J = insert y (insert z ({r,t} : Finset ℕ)) from rfl,
      Finset.prod_insert (show y ∉ ({z,r,t} : Finset ℕ) by
        simp [hyz, neEN hyE hrN, neEN hyE htN]),
      Finset.prod_insert (show z ∉ ({r,t} : Finset ℕ) by simp [neEN hzE hrN, neEN hzE htN]),
      Finset.prod_pair hrt]
    ring
  have hCombined : (cf x * cf q * cf s) * (cf y * cf z * cf r * cf t) ≤
      2 ^ (if u ≤ 2699 then 375 else 253) := by
    rw [← hProdI, ← hProdJ, ← Finset.prod_union hIJDisj]
    exact (Finset.prod_le_prod_of_subset_of_one_le' (Finset.union_subset hI hJ)
      (fun p hp _ => Nat.succ_le_of_lt (hPositive p (Finset.mem_sdiff.mp hp).1))).trans hOutside
  have hxPos := hPositive x (hBG hxB)
  have hqPos := hPositive q (hBG hqB)
  have hsPos := hPositive s (hNG hsN)
  have hElevenPos : 0 < cf y * cf z * cf r * cf t :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPositive y (hEG hyE))
      (hPositive z (hEG hzE))) (hPositive r (hNG hrN))) (hPositive t (hNG htN))
  have huNot : u ≠ 3761 := by
    intro hu
    have hUpper : cf x * cf q * cf s ≤ 2 ^ 253 := calc
      _ ≤ (cf x * cf q * cf s) * (cf y * cf z * cf r * cf t) :=
        Nat.le_mul_of_pos_right _ hElevenPos
      _ ≤ _ := by simpa [hu] using hCombined
    have hLower := nine_occupied_sophie_pair_cost_3761 sign
      (show (if sign then plusBlock 3761 else minusBlock 3761) = x * q by
        simpa only [Q, hu] using hQ)
      hxPos hqPos hsPos hxShape hqShape hsShape
      (show w s ≤ 1885 by omega) hLow
    exact (hLower.trans_le hUpper).not_ge (by decide)
  have huSmall : u = 2657 ∨ u = 2659 := by omega
  have hNorm : occupiedSophieNormalizer u sign * Q sign = occupiedSophieRaw u sign := by
    change occupiedSophieNormalizer u sign *
      (if sign then plusBlock u else minusBlock u) = occupiedSophieRaw u sign
    rcases huSmall with hu | hu <;> rw [hu] <;> cases sign <;> decide +kernel
  have hOccupied := occupied_sophie_pair_cost sign (huSmall.imp_right Or.inl)
    (hQ ▸ hNorm) hxPos hqPos hsPos hxShape hqShape hsShape hsWeight hLow
  have hRest : (2 : ℕ) ^ 172 * (cf y * cf z * cf r * cf t) ≤ 2 ^ 172 * 2 ^ 203 := by
    rw [← pow_add]
    exact (Nat.mul_le_mul_right _ hOccupied.le).trans
      (by simpa [show u ≤ 2699 by omega] using hCombined)
  exact ⟨by omega, cf, hPositive, hShape, hsWeight,
    Nat.le_of_mul_le_mul_left hRest (by decide)⟩

#print axioms core45_nine_eleven_side_small_cofactors

end OMA.Erdos1052Z11NineNonbinaryEarlyBudget
