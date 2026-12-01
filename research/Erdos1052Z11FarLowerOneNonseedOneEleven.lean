import Erdos1052Z11FarLowerBinaryCatalog
import Erdos1052Z11FarTwoNonseedOneElevenCap
import Erdos1052Z11FarThreeQuarterResidue
import Erdos1052Z11HighWeightNonseedSuppliers
import Erdos1052Z11ElevenTerminalCorrection
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLowerOneNonseedOneEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLowerBinaryCatalog (farLowerBinaryHalfIndices core45_far_lower_binary_catalog_and_bound)
open OMA.Erdos1052Z11FarThreeNonseedWeightBudget
  (core45_far_eleven_weight_with_one_large_eleven core45_far_binary_weight_after_large_nonseeds)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052Z11ElevenTerminalCorrection (terminal_eleven_correction_bound)
open OMA.Erdos1052Z11FarThreeQuarterResidue (direct_supplier_correction_with_product_bound)
open OMA.Erdos1052Z11FarTightElevenDirectResidue (least_pos_correction_le_of_dvd_add)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private eleven_weight_pow_le_of_binary_support from Erdos1052Z11FarTwoNonseedOneElevenCap
open private successor_two_eleven_power_le from Erdos1052Z11TwoLargeNonseedElevenBound
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 28000

/-- An eleven seed bounded by the supplied successor controls both the
terminal eleven power and the correction to a binary modulus. -/
theorem terminal_corrections_of_seed_magnitude {e r y Y K k : ℕ}
    (hrPos : 0 < r) (hrBefore : r + 1 ≤ y) (hrDvd : r ∣ y + 1)
    (hSeed : 122 * Y = 1 + 11 ^ e) (hy : y ∣ Y)
    (hRWeight : padicValNat 11 (r + 1) ≤ e) (hrBinary : 2 ^ k ∣ r + 1)
    (hMagnitude : (11 : ℕ) ^ e ≤ K * (r + 1)) :
    (11 : ℕ) ^ padicValNat 11 (r + 1) - 1 ≤ 8 * K ∧
      ∃ δ : ℕ, 0 < δ ∧ δ ≤ 8 * K ∧ 2 ^ k ∣ (1 + 11 ^ e) + δ := by
  let X := 1 + (11 : ℕ) ^ e
  change 122 * Y = X at hSeed
  have hTwoSeed : 2 * X ≤ r * (8 * K) := calc
    _ ≤ 4 * 11 ^ e := by
      dsimp only [X]
      have hPos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
      omega
    _ ≤ 4 * (K * (r + 1)) := Nat.mul_le_mul_left _ hMagnitude
    _ ≤ 4 * (K * (2 * r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ac_rfl
  have hTerminal : r * (11 ^ padicValNat 11 (r + 1) - 1) ≤ r * (8 * K) := calc
    _ ≤ 244 * Y := terminal_eleven_correction_bound
      (show 11 ^ padicValNat 11 (r + 1) ∣ r + 1 from pow_padicValNat_dvd)
      hRWeight hSeed hy (by omega) hrDvd
    _ = 2 * (122 * Y) := by rw [← Nat.mul_assoc]
    _ = 2 * X := by rw [hSeed]
    _ ≤ _ := hTwoSeed
  have hXPos : 0 < X := (by decide : (0 : ℕ) < 1).trans_le (Nat.le_add_right 1 _)
  have hyRaw : y ∣ X := hSeed ▸ hy.mul_left 122
  obtain ⟨δ, hδ, hδr, hDvd⟩ := direct_supplier_correction_with_product_bound
    hXPos hyRaw hrBefore hrDvd hrBinary
  have hδHi : δ ≤ 8 * K := Nat.le_of_mul_le_mul_left
    ((Nat.mul_comm r δ).le.trans (hδr.trans hTwoSeed)) hrPos
  exact ⟨Nat.le_of_mul_le_mul_left hTerminal hrPos, δ, hδ, hδHi, hDvd⟩

private theorem correction_of_single_terminal_budget {m e A r y Y : ℕ}
    (hmLo : 5314 ≤ m) (hmHi : m ≤ 26518) (hrPos : 0 < r)
    (hrWeight : m - 1304 ≤ padicValNat 2 (r + 1))
    (hA : (11 : ℕ) ^ A ≤ 2 ^ (m + 4))
    (heBudget : e ≤ 422 + A + padicValNat 11 (r + 1))
    (hRWeight : padicValNat 11 (r + 1) ≤ e)
    (hSeed : 122 * Y = 1 + 11 ^ e) (hy : y ∣ Y)
    (hrBefore : r + 1 ≤ y) (hrDvd : r ∣ y + 1) :
    1160 ≤ e ∧ e ≤ 8888 ∧ ∃ δ : ℕ, 0 < δ ∧ δ < 2 ^ 2771 ∧ 2 ^ 4010 ∣ (1 + 11 ^ e) + δ := by
  let w := padicValNat 2 (r + 1)
  let j := padicValNat 11 (r + 1)
  let K := (11 : ℕ) ^ 422 * 2 ^ 1308
  let X := 1 + (11 : ℕ) ^ e
  change m - 1304 ≤ w at hrWeight
  change e ≤ 422 + A + j at heBudget
  change j ≤ e at hRWeight
  change 122 * Y = X at hSeed
  have hAHi : A ≤ 7666 := by
    by_contra! hALarge
    have hUpper : (11 : ℕ) ^ 7667 ≤ 2 ^ 26522 :=
      ((Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hALarge).trans hA).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact (by decide +kernel : (2 : ℕ) ^ 26522 < 11 ^ 7667).not_ge hUpper
  have hABound : (11 : ℕ) ^ A ≤ 2 ^ (1308 + w) :=
    hA.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hMagnitude : (11 : ℕ) ^ e ≤ K * (r + 1) := calc
    _ ≤ 11 ^ (422 + A + j) := Nat.pow_le_pow_right (by decide) heBudget
    _ = 11 ^ 422 * 11 ^ A * 11 ^ j := by rw [pow_add, pow_add]
    _ ≤ 11 ^ 422 * 2 ^ (1308 + w) * 11 ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hABound)
    _ = K * (2 ^ w * 11 ^ j) := by dsimp only [K]; rw [pow_add]; ac_rfl
    _ ≤ K * (r + 1) := Nat.mul_le_mul_left K (successor_two_eleven_power_le r)
  have hrBinary : (2 : ℕ) ^ 4010 ∣ r + 1 :=
    (pow_dvd_pow 2 (by omega : 4010 ≤ w)).trans pow_padicValNat_dvd
  obtain ⟨hTerminal, δ, hδ, hδHi, hDvd⟩ := terminal_corrections_of_seed_magnitude
    hrPos hrBefore hrDvd hSeed hy hRWeight hrBinary hMagnitude
  change 11 ^ j - 1 ≤ 8 * K at hTerminal
  have hJHi : j ≤ 800 := by
    by_contra! hJLarge
    have hLo : (11 : ℕ) ^ 801 - 1 ≤ 11 ^ j - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hJLarge) 1
    exact (by decide +kernel : 8 * K < (11 : ℕ) ^ 801 - 1).not_ge (hLo.trans hTerminal)
  have hXPos : 0 < X := (by decide : (0 : ℕ) < 1).trans_le (Nat.le_add_right 1 _)
  have hyRaw : y ∣ X := hSeed ▸ hy.mul_left 122
  have heLo : 1160 ≤ e := by
    by_contra! hSmallE
    have hUpper : X < (2 : ℕ) ^ 4010 :=
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ))
       (show e ≤ 1159 by omega)) 1).trans_lt (by decide +kernel)
    exact hUpper.not_ge ((Nat.le_of_dvd (Nat.succ_pos r) hrBinary).trans
      (hrBefore.trans (Nat.le_of_dvd hXPos hyRaw)))
  exact ⟨heLo, by omega, δ, hδ, hδHi.trans_lt (by decide +kernel : 8 * K < 2 ^ 2771), hDvd⟩

/-- A single large eleven factor and a single large nonseed would force a
small, positive binary correction to the raw eleven seed. -/
theorem core45_far_lower_one_nonseed_one_eleven_correction {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → E.card = 1 → N.card = 1 →
      1160 ≤ e ∧ e ≤ 8888 ∧ ∃ δ : ℕ, 0 < δ ∧ δ < 2 ^ 2771 ∧ 2 ^ 4010 ∣ (1 + 11 ^ e) + δ := by
  intro P T G m e E N hCount hE hN
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let Q := T.filter (fun p => p ∣ X)
  let W (p : ℕ) := padicValNat 11 (p + 1)
  let A := ∑ p ∈ B, W p
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hmIndex, hmHi⟩ := core45_far_lower_binary_catalog_and_bound h hS hm4 he4 hb hCore hAbsent hCount
  change m / 2 ∈ farLowerBinaryHalfIndices at hmIndex
  change m ≤ 26518 at hmHi
  have hCheck : farLowerBinaryHalfIndices.all (fun s => decide (2657 ≤ s)) = true := by decide +kernel
  have hmHalf : 2657 ≤ m / 2 := of_decide_eq_true (List.all_eq_true.mp hCheck (m / 2) hmIndex)
  have hmLo : 5314 ≤ m := by omega
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (hTP hp)).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (hGT hp)
  have hSizeG (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hSizeG hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hGCard : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hCounts := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
    Finset.card_union_of_disjoint hBE] at hCounts
  change G.card = B.card + E.card + N.card at hCounts
  have hBCard : B.card = 5 := by omega
  obtain ⟨r, hNSet⟩ := Finset.card_eq_one.mp hN
  have hrN : r ∈ N := hNSet ▸ Finset.mem_singleton_self r
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hrPos : 0 < r := (hPrimeG r hrG).pos
  have hmBudget := core45_far_binary_weight_after_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount
  change m ≤ 1304 + ∑ p ∈ N, padicValNat 2 (p + 1) at hmBudget
  rw [hNSet, Finset.sum_singleton] at hmBudget
  have hrWeight : m - 1304 ≤ padicValNat 2 (r + 1) := by omega
  obtain ⟨y, hyG, hrBefore, hrDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  change y ∈ G at hyG
  have hyNoBinary := high_weight_nonseed_supplier_not_binary hm4 (by omega : 5006 ≤ m)
    hrPos (hPrimeG y hyG) hrDvd (by omega : m / 4 + 6 ≤ padicValNat 2 (r + 1))
  have hyRaw : y ∣ 1 + 11 ^ e := by
    by_contra hyNoEleven
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyG, hyNoBinary, hyNoEleven⟩
    have hyEq := Finset.mem_singleton.mp (hNSet ▸ hyN)
    omega
  have hyY : y ∣ Y := (eleven_normalized_dvd_iff he4 (hPrimeG y hyG) (hSizeG y hyG)).mpr hyRaw
  have hSeed : 122 * Y = 1 + 11 ^ e := by
    apply Nat.mul_div_cancel'
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hQProd : (∏ p ∈ Q, p) = X := (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hBQ : B ⊆ Q := fun p hp => Finset.mem_filter.mpr
    ⟨hGT (Finset.mem_of_mem_filter _ hp), (Finset.mem_filter.mp hp).2⟩
  have hXBound : X ≤ 2 ^ (m - 1) := by
    dsimp only [X]
    apply Nat.div_le_of_le_mul
    have hPos : 0 < (2 : ℕ) ^ (m - 1) := Nat.pow_pos Nat.zero_lt_two
    have hPower : (2 : ℕ) ^ m = 2 ^ (m - 1) * 2 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    omega
  have hBProd : (∏ p ∈ B, p) ≤ 2 ^ (m - 1) := calc
    _ ≤ ∏ p ∈ Q, p := Finset.prod_le_prod_of_subset_of_one_le' hBQ fun p hp _ =>
      (hPrimeT p (Finset.mem_of_mem_filter _ hp)).pos
    _ = X := hQProd
    _ ≤ _ := hXBound
  have hExponent : (m - 1) + B.card ≤ m + 4 := by rw [hBCard]; omega
  have hA : (11 : ℕ) ^ A ≤ 2 ^ (m + 4) :=
    (eleven_weight_pow_le_of_binary_support (B := B) (m := m - 1)
      (fun p hp => hPrimeG p (Finset.mem_of_mem_filter _ hp)) hBProd).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two hExponent)
  have heBudget := core45_far_eleven_weight_with_one_large_eleven h hS hm4 he4 hb hCore hAbsent hCount hE
  change e ≤ 422 + A + ∑ p ∈ N, W p at heBudget
  rw [hNSet, Finset.sum_singleton] at heBudget
  have heEq : e = ∑ p ∈ P, W p := core45_eleven_weight_eq hP hBalance hm4 he4
  have hrEleven : W r ≤ e := by
    rw [heEq]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hTP (hGT hrG))
  exact correction_of_single_terminal_budget hmLo hmHi hrPos hrWeight hA heBudget hrEleven
    hSeed hyY hrBefore hrDvd

/-- A uniform lower bound for the residue gap excludes one large nonseed
when the normalized eleven seed has exactly one large factor. -/
theorem core45_far_exclude_one_nonseed_one_eleven_of_gap {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → E.card = 1 →
      (1160 ≤ e → e ≤ 8888 → (2 : ℕ) ^ 2771 ≤ 2 ^ 4010 - (1 + 11 ^ e) % 2 ^ 4010) → N.card ≠ 1 := by
  intro P T G m e E N hCount hE hGap hN
  obtain ⟨heLo, heHi, δ, hδ, hδHi, hDvd⟩ :=
    core45_far_lower_one_nonseed_one_eleven_correction h hS hm4 he4 hb hCore hAbsent hCount hE hN
  exact hδHi.not_ge ((hGap heLo heHi).trans
    (least_pos_correction_le_of_dvd_add (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hδ hDvd))

#print axioms terminal_corrections_of_seed_magnitude
#print axioms core45_far_lower_one_nonseed_one_eleven_correction
#print axioms core45_far_exclude_one_nonseed_one_eleven_of_gap

end OMA.Erdos1052Z11FarLowerOneNonseedOneEleven
