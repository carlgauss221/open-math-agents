import Erdos1052Z11SixPrimeSeedSupportBelow2764
import Erdos1052Z11SixLargeNonseedBudget
import Erdos1052Z11SeedSuccessorShapeBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NoSmallBinaryDivisorBelow2764

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764 (core45_single_large_nonseed_cases_below_2764)
open OMA.Erdos1052Z11SixPrimeSeedSupportBelow2764 (core45_six_prime_seed_support_below_2764)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_large_eleven)
open OMA.Erdos1052Z11SeedSuccessorShapeBound (core45_seed_successor_shape_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 19000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

private theorem binary_block_checks {s A : ℕ} (hs : s = 2657 ∨ s = 2659)
    (hA : A = plusBlock s ∨ A = minusBlock s) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 5 ∧ A ≤ 2 ^ 2660 ∧
      5 * 10 ^ 45 * (2 * 11 ^ 60 * 10 ^ 689) < d * A ∧
      (d * A) % 11 ^ 60 + 5 * 10 ^ 45 < 11 ^ 60 := by
  rcases hA with rfl | rfl
  · refine ⟨if 5 ∣ sophiePlus s then 5 else 1, ?_⟩
    rcases hs with rfl | rfl <;> decide +kernel
  · refine ⟨if 5 ∣ sophiePlus s then 1 else 5, ?_⟩
    rcases hs with rfl | rfl <;> decide +kernel

private theorem prime_factor_mate {A x : ℕ} (hSquarefree : Squarefree A)
    (hCard : A.primeFactors.card = 2) (hx : x ∈ A.primeFactors) :
    ∃ y ∈ A.primeFactors, y ≠ x ∧ A = x * y := by
  obtain ⟨p, q, hpq, hFactors⟩ := Finset.card_eq_two.mp hCard
  have hProd := Nat.prod_primeFactors_of_squarefree hSquarefree
  rw [hFactors, Finset.prod_pair hpq] at hProd
  rcases Finset.mem_insert.mp (hFactors ▸ hx) with rfl | hxQ
  · exact ⟨q, hFactors.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q), hpq.symm, hProd.symm⟩
  · obtain rfl := Finset.mem_singleton.mp hxQ
    exact ⟨p, hFactors.symm ▸ Finset.mem_insert_self p {x}, hpq,
      hProd.symm.trans (Nat.mul_comm p x)⟩

private theorem binary_successor_residue_obstruction {A x u d j : ℕ}
    (hEq : A = x * u) (hdPos : 0 < d) (hdCap : d ≤ 5)
    (hxPos : 0 < x) (hxCap : x ≤ 10 ^ 45)
    (hLo : 5 * 10 ^ 45 * (2 * 11 ^ 60 * 10 ^ 689) < d * A)
    (hRes : (d * A) % 11 ^ 60 + 5 * 10 ^ 45 < 11 ^ 60)
    (hjDvd : 11 ^ j ∣ u + 1) (hBound : u + 1 ≤ 2 * 11 ^ j * 10 ^ 689) :
    False := by
  have hDX : d * x ≤ 5 * 10 ^ 45 := Nat.mul_le_mul hdCap hxCap
  have hAdd : d * A + d * x = d * x * (u + 1) := by
    rw [hEq, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  have hj : 60 ≤ j := by
    by_contra! hjSmall
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hjSmall.le
    have hSmall : d * A ≤ 5 * 10 ^ 45 * (2 * 11 ^ 60 * 10 ^ 689) := calc
      _ ≤ d * A + d * x := Nat.le_add_right _ _
      _ = _ := hAdd
      _ ≤ _ := Nat.mul_le_mul hDX (hBound.trans
        (Nat.mul_le_mul_right (10 ^ 689) (Nat.mul_le_mul_left 2 hPow)))
    exact hLo.not_ge hSmall
  have hDvd : (11 : ℕ) ^ 60 ∣ d * A + d * x := by
    rw [hAdd]
    exact ((pow_dvd_pow 11 hj).trans hjDvd).trans (dvd_mul_left _ _)
  have hZero := Nat.dvd_iff_mod_eq_zero.mp hDvd
  have hDXHi : d * x < (11 : ℕ) ^ 60 :=
    hDX.trans_lt (by decide +kernel : 5 * 10 ^ 45 < (11 : ℕ) ^ 60)
  have hSumHi := (Nat.add_le_add_left hDX ((d * A) % 11 ^ 60)).trans_lt hRes
  rw [Nat.add_mod, Nat.mod_eq_of_lt hDXHi, Nat.mod_eq_of_lt hSumHi] at hZero
  have hDXPos := Nat.mul_pos hdPos hxPos
  omega

/-- In the six-large window below eleven exponent 2764, no small
exterior prime divides the normalized binary seed. -/
theorem core45_no_small_binary_divisor_below_2764 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2764) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → G.card ≤ 6 → ∀ x ∈ S, ¬ x ∣ (2 ^ padicValNat 2 n + 1) / 5 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  let A := plusBlock s
  let B := minusBlock s
  change T.card ≤ 18 → G.card ≤ 6 → ∀ x ∈ S, ¬ x ∣ X
  intro hCount hG x hx hxX
  let U := S.erase x
  obtain ⟨_, hN, hmCases, hK, _, hSCard, _⟩ :=
    core45_single_large_nonseed_cases_below_2764 h hS hm4 he4 hb hCore heHi hCount hG
  change N.card = 1 at hN
  change K.card = 1 at hK
  change m = 5314 ∨ m = 5318 at hmCases
  change S.card = 12 at hSCard
  obtain ⟨_, _, hAB, hSeedT, hSq, _, hCardA, hCardB, hCardY⟩ :=
    core45_six_prime_seed_support_below_2764 h hS hm4 he4 hb hCore heHi hCount hG
  change A * B = X at hAB
  change (X * Y).primeFactors ⊆ T at hSeedT
  change Squarefree (X * Y) at hSq
  change A.primeFactors.card = 2 at hCardA
  change B.primeFactors.card = 2 at hCardB
  change Y.primeFactors.card = 2 at hCardY
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTp (p : ℕ) (hp : p ∈ T) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
  have hxPrime := (hP x (hTp x hxT)).1
  have hxInK : x ∈ K := Finset.mem_filter.mpr ⟨hx, Or.inl hxX⟩
  obtain ⟨k, hKSingleton⟩ := Finset.card_eq_one.mp hK
  have hxK := Finset.mem_singleton.mp (hKSingleton ▸ hxInK)
  have hOnlyK (p : ℕ) (hp : p ∈ K) : p = x :=
    (Finset.mem_singleton.mp (hKSingleton ▸ hp)).trans hxK.symm
  have hPrimeT (p : ℕ) (hp : p.Prime) (hDvd : p ∣ X * Y) : p ∈ T :=
    hSeedT (Nat.mem_primeFactors.mpr ⟨hp, hDvd, hSq.ne_zero⟩)
  have hCoprime : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hBlock : ∃ Z : ℕ, (Z = A ∨ Z = B) ∧ Z.primeFactors.card = 2 ∧ x ∣ Z ∧ Z ∣ X := by
    have hxAB : x ∣ A * B := hAB.symm ▸ hxX
    rcases hxPrime.dvd_mul.mp hxAB with hxA | hxB
    · exact ⟨A, Or.inl rfl, hCardA, hxA, hAB ▸ dvd_mul_right A B⟩
    · exact ⟨B, Or.inr rfl, hCardB, hxB, hAB ▸ dvd_mul_left B A⟩
  obtain ⟨Z, hZ, hCardZ, hxZ, hZX⟩ := hBlock
  have hSqZ := hSq.squarefree_of_dvd (hZX.trans (dvd_mul_right X Y))
  obtain ⟨u, hu, huNe, hZu⟩ :=
    prime_factor_mate hSqZ hCardZ (Nat.mem_primeFactors.mpr ⟨hxPrime, hxZ, hSqZ.ne_zero⟩)
  obtain ⟨huPrime, huZ, _⟩ := Nat.mem_primeFactors.mp hu
  have huX : u ∣ X := huZ.trans hZX
  have huT := hPrimeT u huPrime (huX.trans (dvd_mul_right X Y))
  have huG : u ∈ G := by
    apply Finset.mem_filter.mpr
    refine ⟨huT, lt_of_not_ge fun huCap => ?_⟩
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨huT, huCap⟩
    exact huNe (hOnlyK u (Finset.mem_filter.mpr ⟨huS, Or.inl huX⟩))
  have hYPos : 0 < Y.primeFactors.card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hYPos
  obtain ⟨hyPrime, hyY, _⟩ := Nat.mem_primeFactors.mp hy
  have hyT := hPrimeT y hyPrime (hyY.trans (dvd_mul_left Y X))
  have hyNoX : ¬ y ∣ X := fun hyX => hyPrime.not_dvd_one
    (hCoprime.gcd_eq_one ▸ Nat.dvd_gcd hyX hyY)
  have hyNe : y ≠ x := fun hEq => hyNoX (hEq.symm ▸ hxX)
  have hyG : y ∈ G := by
    apply Finset.mem_filter.mpr
    refine ⟨hyT, lt_of_not_ge fun hyCap => ?_⟩
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hyT, hyCap⟩
    exact hyNe (hOnlyK y (Finset.mem_filter.mpr ⟨hyS, Or.inr hyY⟩))
  have hyBig : 122 < y := (by decide : 122 ≤ (10 : ℕ) ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  have hyRaw := (eleven_normalized_dvd_iff he4 hyPrime hyBig).mp hyY
  have hyNotRaw : ¬ y ∣ 2 ^ m + 1 := fun hyB =>
    hyNoX ((binary_normalized_dvd_iff hm4 hyPrime (by omega)).mpr hyB)
  have hBudget := (core45_six_large_nonseed_budget_of_large_eleven h hS hm4 he4 hb hCore
    hCount hG hyG hyRaw hyNotRaw).2.2
  change m ≤ 2172 + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
  obtain ⟨r, hR⟩ := Finset.card_eq_one.mp hN
  rw [hR, Finset.sum_singleton] at hBudget
  have hrWeight : 3142 ≤ padicValNat 2 (r + 1) := by omega
  have hrLower : (2 : ℕ) ^ 3142 ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r) ((pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd)
  have hsCase : s = 2657 ∨ s = 2659 := by dsimp only [s]; omega
  obtain ⟨d, hdPos, hdCap, hZHi, hLo, hRes⟩ := binary_block_checks hsCase hZ
  have huHi : u ≤ (2 : ℕ) ^ 2660 := (Nat.le_of_dvd (Nat.pos_of_ne_zero hSqZ.ne_zero) huZ).trans hZHi
  have huBefore : u + 1 < r := by
    have hSize : u + 1 + 1 < r + 1 :=
      (Nat.add_le_add_right (Nat.add_le_add_right huHi 1) 1).trans_lt
        ((by decide +kernel : (2 : ℕ) ^ 2660 + 1 + 1 < 2 ^ 3142).trans_le hrLower)
    omega
  have hFive : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have hxRaw : x ∣ 2 ^ m + 1 := hxX.trans (Nat.div_dvd_of_dvd hFive)
  have huRaw : u ∣ 2 ^ m + 1 := huX.trans (Nat.div_dvd_of_dvd hFive)
  obtain ⟨_, _, _, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) E
  have hFactors (p : ℕ) (hpT : p ∈ T) (hpDiv : p ∣ u + 1) : p ∈ U := by
    have hpP := hTp p hpT
    obtain ⟨hp, hp2⟩ := hP p hpP
    have hp11 : p ∉ ({11} : Finset ℕ) := (Finset.mem_filter.mp hpP).2
    have hpNotB : ¬ p ∣ 2 ^ m + 1 := fun hpB => hNoB p hp hp2 hp11 hpB u (hTp u huT) hpDiv
    have hpNotE : ¬ p ∣ 1 + 11 ^ e := fun hpE => hNoE p hp hp2 hp11 hpE u (hTp u huT) hpDiv
    have hpNe : p ≠ x := fun hEq => hpNotB (hEq.symm ▸ hxRaw)
    have hpCap : p ≤ 10 ^ 45 := by
      by_contra! hpBig
      have hpN : p ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpBig⟩, hpNotB, hpNotE⟩
      have hpR := Finset.mem_singleton.mp (hR ▸ hpN)
      exact huBefore.not_ge (hpR ▸ Nat.le_of_dvd (Nat.succ_pos u) hpDiv)
    exact Finset.mem_erase.mpr ⟨hpNe, Finset.mem_filter.mpr ⟨hpT, hpCap⟩⟩
  have hUT : U ⊆ T := fun p hp => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1
  have huOut : u ∉ U := fun huU =>
    (Finset.mem_filter.mp huG).2.not_ge (Finset.mem_filter.mp (Finset.mem_of_mem_erase huU)).2
  obtain ⟨j, hjDvd, hSize⟩ := core45_seed_successor_shape_bound h hS hm4 he4 hb hCore
    huT (Or.inl huRaw) hUT huOut hFactors
  have hUCard : U.card = 11 := by
    dsimp only [U]
    rw [Finset.card_erase_of_mem hx, hSCard]
  have hUProd : (∏ p ∈ U, p) ≤ 10 ^ 495 := calc
    _ ≤ ∏ _p ∈ U, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _ hp =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    _ = _ := by rw [Finset.prod_const, hUCard]; decide +kernel
  have hSize' : u + 1 ≤ 2 * 11 ^ j * 10 ^ 689 := hSize.trans
    (Nat.mul_le_mul_left (2 * 11 ^ j) (calc
      (10 : ℕ) ^ 194 * (∏ p ∈ U, p) ≤ 10 ^ 194 * 10 ^ 495 := Nat.mul_le_mul_left _ hUProd
      _ = _ := by decide +kernel))
  exact binary_successor_residue_obstruction hZu hdPos hdCap hxPrime.pos
    (Finset.mem_filter.mp hx).2 hLo hRes hjDvd hSize'

#print axioms core45_no_small_binary_divisor_below_2764

end OMA.Erdos1052Z11NoSmallBinaryDivisorBelow2764
