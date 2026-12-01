import Erdos1052Z11SixPrimeSeedSupportBelow2764
import Erdos1052Z11SingleLargeNonseedAt2446
import Erdos1052Z11SingleLargeNonseedAt2458And2558
import Erdos1052Z11SixLargeNonseedBudget
import Erdos1052Z11SeedSuccessorShapeBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NoSmallElevenBelow2764

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixPrimeSeedSupportBelow2764 (core45_six_prime_seed_support_below_2764)
open OMA.Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764 (core45_single_large_nonseed_cases_below_2764)
open OMA.Erdos1052Z11SingleLargeNonseedAt2446 (core45_single_large_nonseed_at_2446)
open OMA.Erdos1052Z11SingleLargeNonseedAt2458And2558
  (core45_single_large_nonseed_at_2458 core45_single_large_nonseed_at_2558)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_large_eleven)
open OMA.Erdos1052Z11SeedSuccessorShapeBound (core45_seed_successor_shape_bound)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

/-- The unique large nonseed has a large binary successor weight and
a direct supplier in the normalized eleven seed. -/
theorem core45_large_nonseed_eleven_supplier_below_2764 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2764) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 18 → G.card ≤ 6 →
      ∃ r, N = {r} ∧ 2 ^ 3142 ∣ r + 1 ∧
        ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ ¬ y ∣ 2 ^ m + 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 18 → G.card ≤ 6 →
    ∃ r, N = {r} ∧ 2 ^ 3142 ∣ r + 1 ∧
      ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ ¬ y ∣ 2 ^ m + 1
  intro hCount hG
  obtain ⟨heCases, hOne, hmCases, _, _, _, _⟩ :=
    core45_single_large_nonseed_cases_below_2764 h hS hm4 he4 hb hCore heHi hCount hG
  change m = 5314 ∨ m = 5318 at hmCases
  have hmLo : 5314 ≤ m := by omega
  have hSupplier : ∃ r, N = {r} ∧ ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ ¬ y ∣ 2 ^ m + 1 := by
    rcases heCases with he | he | he
    · obtain ⟨r, hr, _, hy⟩ :=
        core45_single_large_nonseed_at_2446 h hS hm4 he4 hb hCore he hmLo hCount hG hOne
      exact ⟨r, hr, hy⟩
    · obtain ⟨r, hr, _, hy⟩ :=
        core45_single_large_nonseed_at_2458 h hS hm4 he4 hb hCore he hmLo hCount hG hOne
      exact ⟨r, hr, hy⟩
    · obtain ⟨r, hr, _, hy⟩ :=
        core45_single_large_nonseed_at_2558 h hS hm4 he4 hb hCore he hmLo hCount hG hOne
      exact ⟨r, hr, hy⟩
  obtain ⟨r, hr, y, hyG, hry, hrDvd, hyY, hyNotBinary⟩ := hSupplier
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hyP : y ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyG).1).1
  have hySmall : 122 < y := (by decide +kernel : 122 ≤ (10 : ℕ) ^ 45).trans_lt
    (Finset.mem_filter.mp hyG).2
  have hyRaw := (eleven_normalized_dvd_iff he4 (hP y hyP).1 hySmall).mp hyY
  obtain ⟨_, _, hBudget⟩ := core45_six_large_nonseed_budget_of_large_eleven
    h hS hm4 he4 hb hCore hCount hG hyG hyRaw hyNotBinary
  change m ≤ 2172 + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
  rw [hr, Finset.sum_singleton] at hBudget
  have hPow : (2 : ℕ) ^ 3142 ∣ r + 1 :=
    (Nat.pow_dvd_pow 2 (show 3142 ≤ padicValNat 2 (r + 1) by omega)).trans pow_padicValNat_dvd
  exact ⟨r, hr, hPow, y, hyG, hry, hrDvd, hyY, hyNotBinary⟩

private theorem eleven_power_le_cofactor {e x y j : ℕ}
    (hScale : 122 * (x * y) = 1 + 11 ^ e) (hSmall : 122 * x + 1 < 11 ^ e)
    (hDvd : 11 ^ j ∣ y + 1) : 11 ^ j ≤ 122 * x + 1 := by
  have hRem : ∀ {i : ℕ}, i ≤ j → i ≤ e → 11 ^ i ∣ 122 * x + 1 := by
    intro i hij hie
    have hY := (Nat.pow_dvd_pow 11 hij).trans hDvd
    have hE := Nat.pow_dvd_pow 11 hie
    apply (Nat.dvd_add_iff_right hE).mpr
    have hEq : 11 ^ e + (122 * x + 1) = (122 * x) * (y + 1) := by
      rw [mul_add, mul_one, mul_assoc, hScale]
      ac_rfl
    rw [hEq]
    exact hY.mul_left (122 * x)
  have hj : j < e := by
    by_contra! h
    exact hSmall.not_ge (Nat.le_of_dvd (Nat.succ_pos _) (hRem h le_rfl))
  exact Nat.le_of_dvd (Nat.succ_pos _) (hRem le_rfl hj.le)

private theorem small_eleven_cofactor_impossible {e x y r k : ℕ}
    (he : e = 2446 ∨ e = 2458 ∨ e = 2558)
    (hxPos : 0 < x) (hxHi : x ≤ 10 ^ 104)
    (hY : x * y = ((1 + (11 : ℕ) ^ e) / 122)) (hSucc : y + 1 = r * k)
    (hPower : 2 ^ 3142 ∣ r + 1)
    (hK : k ≤ 2 * (122 * x + 1) * 10 ^ 194 * 10 ^ 540) : False := by
  let M : ℕ := 2 ^ 3142
  let D := x * (k + 1)
  have hDPos : 0 < D := Nat.mul_pos hxPos (Nat.succ_pos _)
  have hKMax : k ≤ 2 * (122 * 10 ^ 104 + 1) * 10 ^ 194 * 10 ^ 540 :=
    hK.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.mul_le_mul_left 122 hxHi) 1))))
  have hDMax : D ≤ 10 ^ 104 * (2 * (122 * 10 ^ 104 + 1) * 10 ^ 194 * 10 ^ 540 + 1) :=
    Nat.mul_le_mul hxHi (Nat.add_le_add_right hKMax 1)
  have hTiny : ((1 + (11 : ℕ) ^ e) / 122) % M + D < M :=
    (Nat.add_le_add_left hDMax _).trans_lt
      (by rcases he with rfl | rfl | rfl <;> dsimp only [M] <;> decide +kernel)
  have hEq : ((1 + (11 : ℕ) ^ e) / 122) + D = (x * k) * (r + 1) := by
    rw [← hY]
    dsimp only [D]
    calc
      x * y + x * (k + 1) = x * ((y + 1) + k) := by ring
      _ = _ := by rw [hSucc]; ring
  have hZero : (((1 + (11 : ℕ) ^ e) / 122) + D) % M = 0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    rw [hEq]
    exact hPower.mul_left (x * k)
  have hDLt : D < M := (Nat.le_add_left D _).trans_lt hTiny
  have hRem : (((1 + (11 : ℕ) ^ e) / 122) + D) % M = ((1 + (11 : ℕ) ^ e) / 122) % M + D := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hDLt, Nat.mod_eq_of_lt hTiny]
  rw [hRem] at hZero
  exact (ne_of_gt (lt_of_lt_of_le hDPos (Nat.le_add_left _ _))) hZero

/-- In the six-large window below eleven exponent 2764, neither prime factor of
the normalized eleven seed lies at or below \(10^{104}\). -/
theorem core45_no_eleven_prime_divisor_le_104_below_2764 {n b x : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2764) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → x.Prime → x ≤ 10 ^ 104 →
      ¬ x ∣ (1 + 11 ^ n.factorization 11) / 122 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  change T.card ≤ 18 → G.card ≤ 6 → x.Prime → x ≤ 10 ^ 104 → ¬ x ∣ Y
  intro hCount hG hxPrime hxMax hxY
  change e < 2764 at heHi
  obtain ⟨heCases, _, _, _, _, hSCard, _⟩ :=
    core45_single_large_nonseed_cases_below_2764 h hS hm4 he4 hb hCore heHi hCount hG
  change S.card = 12 at hSCard
  change e = 2446 ∨ e = 2458 ∨ e = 2558 at heCases
  obtain ⟨r, hrN, hPower, y, hyG, hry, hrDvd, hyY, _⟩ :=
    core45_large_nonseed_eleven_supplier_below_2764 h hS hm4 he4 hb hCore heHi hCount hG
  change N = {r} at hrN
  change y ∈ G at hyG
  change y ∣ Y at hyY
  have hrG : r ∈ G := (Finset.mem_filter.mp (hrN.symm ▸ Finset.mem_singleton_self r : r ∈ N)).1
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hyT := hGT hyG
  have hyP := hTP hyT
  have hySmall : 122 < y := (by decide +kernel : 122 ≤ (10 : ℕ) ^ 45).trans_lt
    (Finset.mem_filter.mp hyG).2
  have hyPrime := (hP y hyP).1
  have hyRaw := (eleven_normalized_dvd_iff he4 hyPrime hySmall).mp hyY
  have hxy : x ≠ y := ne_of_lt (hxMax.trans_lt (calc
    _ < (2 : ℕ) ^ 3142 := by decide +kernel
    _ ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hPower
    _ ≤ y := by omega))
  obtain ⟨_, _, _, _, hSq, _, _, _, hYCard⟩ :=
    core45_six_prime_seed_support_below_2764 h hS hm4 he4 hb hCore heHi hCount hG
  change Squarefree (X * Y) at hSq
  change Y.primeFactors.card = 2 at hYCard
  have hYSq := hSq.squarefree_of_dvd (dvd_mul_left Y X)
  have hYPair : ({x, y} : Finset ℕ) = Y.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨hxPrime, hxY, hYSq.ne_zero⟩
      · exact Nat.mem_primeFactors.mpr ⟨hyPrime, hyY, hYSq.ne_zero⟩
    · rw [hYCard, Finset.card_pair hxy]
  have hYProd : x * y = Y := by
    rw [← Nat.prod_primeFactors_of_squarefree hYSq, ← hYPair, Finset.prod_pair hxy]
  have hScale : 122 * (x * y) = 1 + 11 ^ e := by
    rw [hYProd]
    apply Nat.mul_div_cancel'
    rcases heCases with he | he | he <;> rw [he] <;> decide +kernel
  let U := insert r S
  have hyOut : y ∉ U := by
    intro hU
    rcases Finset.mem_insert.mp hU with hyEq | hyS
    · exact hry.ne hyEq.symm
    · exact (Finset.mem_filter.mp hyG).2.not_ge (Finset.mem_filter.mp hyS).2
  obtain ⟨_, _, _, hBinaryOnce, _, _, _, hElevenOnce⟩ :=
    facts hP (supported_eleven (e := e)) E
  have hFactors (p : ℕ) (hpT : p ∈ T) (hDiv : p ∣ y + 1) : p ∈ U := by
    by_cases hpSmall : p ≤ 10 ^ 45
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpT, hpSmall⟩)
    have hpP := hTP hpT
    obtain ⟨hp, hp2⟩ := hP p hpP
    have hpNot11 := (Finset.mem_filter.mp hpP).2
    have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge hpSmall⟩
    have hpB : ¬ p ∣ 2 ^ m + 1 := fun hD => hBinaryOnce p hp hp2 hpNot11 hD y hyP hDiv
    have hpE : ¬ p ∣ 1 + 11 ^ e := fun hD => hElevenOnce p hp hp2 hpNot11 hD y hyP hDiv
    have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hpG, hpB, hpE⟩
    exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hrN ▸ hpN)))
  obtain ⟨j, hElevenDvd, hSucc⟩ := core45_seed_successor_shape_bound
    h hS hm4 he4 hb hCore hyT (Or.inr hyRaw) (Finset.insert_subset (hGT hrG) hST) hyOut hFactors
  have hElevenLe : (11 : ℕ) ^ j ≤ 122 * x + 1 :=
    eleven_power_le_cofactor hScale
      (((Nat.add_le_add_right (Nat.mul_le_mul_left 122 hxMax) 1).trans_lt
        (by decide +kernel : 122 * (10 : ℕ) ^ 104 + 1 < 11 ^ 2446)).trans_le
        (Nat.pow_le_pow_right (by decide) (show 2446 ≤ e by omega)))
      hElevenDvd
  obtain ⟨k, hk⟩ := hrDvd
  have hrS : r ∉ S := fun hr =>
    (Finset.mem_filter.mp hrG).2.not_ge (Finset.mem_filter.mp hr).2
  have hRawK : k ≤ 2 * 11 ^ j * 10 ^ 194 * (∏ p ∈ S, p) := by
    apply Nat.le_of_mul_le_mul_left _ (hP r (hTP (hGT hrG))).1.pos
    calc
      r * k = y + 1 := hk.symm
      _ ≤ 2 * 11 ^ j * (10 ^ 194 * ∏ p ∈ U, p) := hSucc
      _ = _ := by dsimp only [U]; rw [Finset.prod_insert hrS]; ac_rfl
  have hSCap : (∏ p ∈ S, p) ≤ 10 ^ 540 := by
    apply (Finset.prod_le_pow_card S id (10 ^ 45)
      (fun p hp => (Finset.mem_filter.mp hp).2)).trans
    rw [hSCard, ← pow_mul]
  have hKCap := hRawK.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hElevenLe)) hSCap)
  exact small_eleven_cofactor_impossible heCases hxPrime.pos hxMax hYProd hk hPower hKCap

/-- The unique small seed prime in this window must divide the binary seed. -/
theorem core45_no_small_eleven_divisor_below_2764 {n b x : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2764) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → G.card ≤ 6 → x ∈ S →
      ¬ x ∣ (1 + 11 ^ n.factorization 11) / 122 := by
  dsimp only
  intro hCount hG hx
  obtain ⟨hxT, hxHi⟩ := Finset.mem_filter.mp hx
  have hxP := (Finset.mem_sdiff.mp hxT).1
  have hxPrime : x.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hxP))
  exact core45_no_eleven_prime_divisor_le_104_below_2764 h hS hm4 he4 hb hCore heHi hCount hG
    hxPrime (hxHi.trans (by decide +kernel))

#print axioms core45_large_nonseed_eleven_supplier_below_2764
#print axioms core45_no_eleven_prime_divisor_le_104_below_2764
#print axioms core45_no_small_eleven_divisor_below_2764

end OMA.Erdos1052Z11NoSmallElevenBelow2764
